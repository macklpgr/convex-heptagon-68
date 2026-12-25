"""run.py [-j N] [-t SEC] [-m MODE] [--noproof] FAM[:KEY] ...   encode, solve with LRAT, replay, log to log.jsonl"""
import sys, os, time, json, subprocess, argparse, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.mkdtemp()
ap = argparse.ArgumentParser(); ap.add_argument("-j", type=int, default=4); ap.add_argument("-t", type=int, default=600)
ap.add_argument("-m", type=int); ap.add_argument("--one"); ap.add_argument("--log", default="new.jsonl"); ap.add_argument("rows", nargs="*"); a = ap.parse_args()
if a.one:      # child: encode only
    sys.path.insert(0, here); from conf import row
    fam, key, out, mode = a.one.split(":"); E = row(fam, key, None if mode == "None" else int(mode)).build(); E.write(out)
    print(E.n, E.nv, len(E.c)); sys.exit()
def one(r):
    fam, key = r; b = f"{tmp}/own_{fam}_{key.replace('+','p')}"; t0 = time.time()
    o = subprocess.run(["nice", "-n", "5", sys.executable, __file__, "--one", f"{fam}:{key}:{b}.cnf:{a.m}"], capture_output=True, text=True)
    if o.returncode: return dict(fam=fam, key=key, error=o.stderr[-300:])
    n, nv, nc = map(int, o.stdout.split()); t1 = time.time()
    c = subprocess.run(["nice", "-n", "5", "cadical", "--seed=0", "-q", "-t", str(a.t), "--lrat", "--no-binary", b+".cnf", b+".lrat"], stdout=subprocess.DEVNULL).returncode
    t2 = time.time(); v = {}
    if c == 20:
        p = subprocess.run(["nice", "-n", "5", sys.executable, "-I", here+"/../es7.py", "replay", b+".cnf", b+".lrat"], capture_output=True, text=True)
        v = json.loads(p.stdout) if p.returncode == 0 else {"err": p.stderr[-200:]}
    d = dict(fam=fam, key=key, mode=a.m, names=n, vars=nv, clauses=nc, result={10: "SAT", 20: "UNSAT"}.get(c, "TIMEOUT"), enc_s=round(t1-t0, 1), solve_s=round(t2-t1, 1),
             replay_s=round(time.time()-t2, 1), lrat_bytes=os.path.getsize(b+".lrat") if os.path.exists(b+".lrat") else 0, verified=v.get("unsat_verified", False), derived=v.get("derived_clauses"), cnf_sha256=v.get("cnf_sha256"), err=v.get("err"))
    for x in (".cnf", ".lrat"):
        if os.path.exists(b+x): os.remove(b+x)
    return d
R = [l.split("\t")[:2] for l in open(here+"/../ledger.tsv") if l[0] in "PSTDC" and l[1] == "\t"]
sel = [r for w in a.rows for r in R if (w == r[0] or w == ":".join(r))]
with ThreadPoolExecutor(a.j) as ex, open(here+"/"+a.log, "a") as f:
    for d in ex.map(one, sel):
        f.write(json.dumps(d)+"\n"); f.flush(); print(d['fam'], d['key'], d.get('names'), d.get('clauses'), d.get('result'), d.get('enc_s'), d.get('solve_s'), d.get('replay_s'), d.get('verified'), d.get('err') or d.get('error') or '', flush=True)
