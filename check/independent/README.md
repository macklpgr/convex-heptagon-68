# A second encoding

These programs describe the same 153 configurations as [`ledger.tsv`](../ledger.tsv), but they were written from the text of the proof by an AI system that had not seen `generate.cpp`. The formulas are different. All 153 are unsatisfiable, and the certificates were replayed. [`results.jsonl`](results.jsonl) has one line for each.

- `conf.py` builds the configurations
- `enc.py` turns them into clauses
- `run.py` solves and replays them. It needs CaDiCaL 3.1.1.

```sh
python3 run.py -j 4 T C      # two families
python3 run.py -j 4 P S T D C
```
