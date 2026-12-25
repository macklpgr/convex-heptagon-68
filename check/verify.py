"""Check coverage, regenerate inputs, then call es7.py replay on each proof."""
from itertools import product
from pathlib import Path
from collections import Counter
import argparse
if not __debug__:
    raise SystemExit("Checks require assertions. Remove -O and unset PYTHONOPTIMIZE.")
import gzip
import hashlib
import json
import os
import subprocess as sp
import sys
import tempfile

base = Path(__file__).resolve().parent

def coverage(records):
    # The first digit is an optional witness level. Only the existence
    # of one valid relaxation per required row matters.
    expected = Counter()
    for letters in product("abc", repeat=4):
        word = "".join(letters)
        if word[0]=="c" and "a" not in word[:-1]:
            continue
        expected["P",word] += 1
    for length,shared in ((3,0),(2,2),(1,3)):
        for letters in product("abc",repeat=length):
            word="".join(letters)
            if word[0]=="c" and "a" not in word:
                continue
            if length==1 and word!="a":
                continue
            for r in range(shared+1):
                expected["S",word+"_"+"l"*(shared-r)+"r"*r+"__"]+=1
    expected["D","510F+"]+=1
    for number in ("2","4"):
        expected["C",number+"109a+L"]+=1
        expected["C","1"+number+"09a+R"]+=1
    for word in ("b","c"):
        expected["C","4109"+word+"+L"]+=1
    for word in ("bb","bc","cb","cc"):
        expected["C","2109"+word+"+L"]+=1
    for k,l in product(range(1,5),repeat=2):
        if l<=k and k+l>=4:
            # No earlier paid steps. Reflection is available.
            incident = 1 if k==l==2 else 0
            prefix = f"{k}{l}{incident}{k+l-2}"
            if k+l>=7:
                expected["D",prefix+"+df"]+=1
            else:
                expected["T",prefix]+=1
        if k+l>=3:
            # One earlier b. Its orientation is fixed.
            for incident in ((1,2) if k+l==3 else (0,)):
                flags="f" if k+l==4 else "df"
                expected["D",f"{k}{l}{incident}{k+l-1}b+{flags}"]+=1
    actual=Counter()
    for family,key,steps,cnf_hash,proof_hash in records:
        assert key[0] in ("0237" if family in "PS" else "023")
        if family=="S" and key[0]=="7":
            assert key.split("_")[1]
        actual[family,key[1:]]+=1
    assert expected==actual, (expected-actual,actual-expected)

def projected(raw,proof,leaf):
    """Retain every original input hint, renumbering only input references."""
    lines=[]
    refs={1}
    for line in raw.splitlines():
        fields=list(map(int,line.split()))
        cut=fields.index(0,1)+1
        assert fields[-1]==0
        hints=fields[cut:-1]
        refs.update(hints)
        lines.append((fields[:cut],hints))
    first=lines[0][0][0]
    used=sorted(i for i in refs if i<first)
    assert used[0]==1
    renum={old:new for new,old in enumerate(used,1)}
    leaf.write_text("".join(str(i)+"\n"for i in used))
    with proof.open("w")as f:
        for clause,hints in lines:
            print(*clause,*(renum[i]if i<first else i for i in hints),0,file=f)
    return len(used)

def digest(path):
    h=hashlib.sha256()
    with path.open("rb")as f:
        while b:=f.read(1<<20):
            h.update(b)
    return h.hexdigest()

def main():
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--checker",type=Path,default=base/"es7.py")
    opts.add_argument("--full",action="store_true",help="regenerate full CNFs and replay all unsliced proofs")
    opts.add_argument("--hash-full",action="store_true",help="also compare hashes of the full CNFs")
    opts.add_argument("--case",action="append",help="only replay this case key")
    args=opts.parse_args()
    records=[row.split()for row in (base/"ledger.tsv").read_text().splitlines()]
    coverage(records)
    assert not args.case or set(args.case)<={row[1]for row in records}
    with tempfile.TemporaryDirectory(dir=base)as directory:
        work=Path(directory)
        app=work/"generate"
        sp.run(["c++","-std=c++17","-O2",base/"generate.cpp","-o",app],
               check=True,env=dict(os.environ,TMPDIR=directory))
        cnf=work/"input.cnf"
        proof=work/"proof.lrat"
        leaf=work/"inputs.txt"
        counts=Counter()
        with gzip.open(base/"proofs.lrat.gz","rb")as f:
            for family,key,amount,cnf_hash,proof_hash in records:
                raw=b"".join(f.readline()for _ in range(int(amount)))
                assert hashlib.sha256(raw).hexdigest()==proof_hash
                if args.case and key not in args.case:
                    continue
                cmd=[app,family,key,cnf]
                if args.full or args.hash_full:
                    sp.run(cmd,check=True)
                    assert digest(cnf)==cnf_hash,(family,key)
                if args.full:
                    proof.write_bytes(raw)
                    with cnf.open()as g:
                        used=int(g.readline().split()[-1])
                else:
                    used=projected(raw,proof,leaf)
                    sp.run(cmd+[leaf],check=True)
                ret=json.loads(sp.check_output([sys.executable,"-B",args.checker,"replay",cnf,proof]))
                assert ret["unsat_verified"] and ret["derived_clauses"]==int(amount)
                print(family,key,used,amount,ret["cnf_sha256"],ret["proof_sha256"],flush=True)
                counts.update(rows=1,inputs=used,steps=int(amount))
            assert f.read()==b""
        print(f"{counts['rows']} refutations, {counts['inputs']} inputs, {counts['steps']} additions")
if __name__=="__main__":
    assert __debug__
    main()
