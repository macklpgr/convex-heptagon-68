"""Check that ledger.tsv has a row for every case the proof needs, counted here directly from the paper."""
from collections import Counter
from itertools import product
from pathlib import Path
need = Counter()
words = lambda n: ["".join(w) for w in product("abc", repeat=n)]
for w in words(4):                                   # (P) four charged moves
    if not (w[0] == "c" and "a" not in w[:3]): need["P", w] += 1
for n, shared in ((3, 0), (2, 2), (1, 3)):           # (S) moves before a split, shared labels
    for w in words(n):
        if (w[0] == "c" and "a" not in w) or (n == 1 and w != "a"): continue
        for r in range(shared + 1): need["S", w, "l" * (shared - r) + "r" * r] += 1
for size in "24":                                    # cycles
    for side in "LR": need["C", "a", side, size] += 1
for w, size in [("b", "4"), ("c", "4")] + [(w, "2") for w in ("bb", "bc", "cb", "cc")]: need["C", w, "L", size] += 1
need["D", "five"] += 1
for k, l in product(range(1, 5), repeat=2):          # numbers of paths, limit on labels
    if l <= k and k + l >= 4: need["T/D", "", k, l, 1 if k == l == 2 else 0, k + l - 2] += 1
    if k + l >= 3:
        for h in ((1, 2) if k + l == 3 else (0,)): need["T/D", "b", k, l, h, k + l - 1] += 1
have = Counter()
for line in open(Path(__file__).with_name("ledger.tsv")):
    f, key = line.split("\t")[:2]; key = key[1:]     # the first digit only chooses extra witnesses
    if f == "P": have["P", key] += 1
    elif f == "S": w, s = key.split("_")[:2]; have["S", w, s] += 1
    elif key == "510F+": have["D", "five"] += 1
    else:
        k, l, h, limit = (int(c) for c in key[:4]); rest, flag = (key[4:] + "+").split("+")[:2]
        if f == "C": have["C", rest, flag, str(max(k, l))] += 1
        else: have["T/D", rest, k, l, h, limit] += 1
assert have == need, (have - need, need - have)
print("all", sum(need.values()), "cases are in the ledger, and no others")
