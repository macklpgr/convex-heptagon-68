# Twenty-two points meet every six-cup

The [paper](../paper/main.tex) gives the geometric proof. The [assignment](assignment.md) explains why any counterexample would satisfy one of the 153 formulas.

## Check the stored proofs

From this directory, with Python 3.9 or later and a C++17 compiler, run

```sh
python3 coverage.py
python3 verify.py
```

The second command checks the ledger and the hashes of the stored proofs, regenerates the input clauses they use, then checks each deduction. This requires no SAT solver. Expect 153 refutations, 260,065 input clauses and 140,781 additions. Use `python3 verify.py --full` to regenerate and hash the complete formulas and replay against all input clauses. This takes much longer.

## Generate fresh proofs

With CaDiCaL 3.1.1 installed, run `python3 replay.py 2` for two workers. The log of our own run is `replay.jsonl`. Its proofs took 32,757,771 steps. Their lengths can differ from those of the compact proofs in `proofs.lrat.gz`. The two runs use the same formulas. The proof hashes in `ledger.tsv` refer to the compact proofs.

These checks cover the finite computation. The geometric reduction and the application of Rey González’s 44-point bound require separate mathematical review.
