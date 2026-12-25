# A second encoding

These programs describe the same 153 configurations as [`ledger.tsv`](../ledger.tsv), but they were written from the text of the proof by an AI system that did not open `generate.cpp`. It had read the description of the clauses in [`assignment.md`](../assignment.md), so this is not a blind reconstruction. The formulas are different. All 153 are unsatisfiable, and the certificates were replayed. [`results.jsonl`](results.jsonl) has one line for each.

- `conf.py` builds the configurations
- `enc.py` turns them into clauses
- `run.py` solves and replays them. It needs CaDiCaL 3.1.1.

```sh
python3 run.py -j 4 T C      # two families
python3 run.py -j 4 P S T D C
```
