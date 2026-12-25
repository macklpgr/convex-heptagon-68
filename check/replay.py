"""Rebuild the 153 formulas, compare each with the hash in ledger.tsv, refute it with CaDiCaL and replay the certificate.

Needs a C++17 compiler and CaDiCaL 3.1.1 on the PATH.  usage: python3 replay.py [workers]
"""
import hashlib, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here = Path(__file__).resolve().parent
rows = [l.rstrip("\n").split("\t") for l in open(here / "ledger.tsv") if l.strip()]

def check(job):
    n, (family, key, _, want, _), tmp = job
    cnf, proof = f"{tmp}/{n}.cnf", f"{tmp}/{n}.lrat"
    subprocess.run([f"{tmp}/generate", family, key, cnf], check=True, capture_output=True)
    got = hashlib.sha256(Path(cnf).read_bytes()).hexdigest()
    code = subprocess.run(["cadical", "--seed=0", "-q", "--lrat", "--no-binary", cnf, proof], stdout=subprocess.DEVNULL).returncode
    steps, ok = 0, False
    if code == 20:
        out = subprocess.run([sys.executable, "-I", str(here / "es7.py"), "replay", cnf, proof], capture_output=True, text=True).stdout
        v = json.loads(out.strip().split("\n")[-1])
        steps, ok = v["derived_clauses"], v["unsat_verified"] is True and v["cnf_sha256"] == got == want
    for f in (cnf, proof):
        if os.path.exists(f): os.remove(f)
    print(f"{family} {key:14s} {'ok' if ok else 'FAILED'}  {steps} steps", flush=True)
    return ok, steps

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["c++", "-std=c++17", "-O2", "-w", str(here / "generate.cpp"), "-o", f"{tmp}/generate"], check=True)
        with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as ex:
            r = list(ex.map(check, [(n, row, tmp) for n, row in enumerate(rows)]))
    good = sum(ok for ok, _ in r)
    print(f"{good} of {len(rows)} formulas are the recorded ones, unsatisfiable, with accepted certificates. {sum(s for _, s in r)} steps.")
    sys.exit(good != len(rows) or len(rows) != 153)
