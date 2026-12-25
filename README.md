# 68 points force a convex heptagon

Put 68 points in the plane, no three on a line. Seven of them are the vertices of a convex heptagon. The best earlier bound we know of was 69, by [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69). The conjectured answer is 33.

What we prove is this. Order the points from left to right. A *six-cup* is six points on the graph of a convex function, a *six-cap* six points on the graph of a concave one.

> **Theorem.** If a set has no six-cap and no convex heptagon, then **at most 22** points suffice to meet all of its six-cups.

Rey González proved that a set without six-cups, six-caps and convex heptagons has at most 44 points. A suitable projection turns a set of 68 points without a convex heptagon into 67 points without a six-cap. Remove 22 points and at least 45 are left, which is one too many.

- [The paper](paper/main.pdf) ([source](paper/main.tex)), also on Hexagon as [2612.07752](https://hexagonmath.org/2612.07752)
- [The 153 formulas](check/generate.cpp) behind the finite steps, a [list of them](check/ledger.tsv), and the [reason for every clause](check/assignment.md)
- [A second encoding](check/independent) of the same 153 cases, written from the text without opening the first program
- [A short Lean proof](lean/Heptagon/Transversal.lean) that the theorem and the bound 44 give 68
- [The Lean proof](https://github.com/macklpgr/convex-heptagon-lean) by Wilhelm Klopp that 68 points are enough, given that the formulas are unsatisfiable

## What to trust

The theorem is a written proof plus 153 formulas that a SAT solver found unsatisfiable. The certificates are replayed by a separate program. The number 68 also needs the bound of 44, which has a public Lean proof by its author. We have not rerun that proof, but AI agents of one of us solved the 62 formulas behind it again and replayed the certificates. The step from the formulas to 68 points is [proved in Lean](https://github.com/macklpgr/convex-heptagon-lean). Lean does not check that the formulas are unsatisfiable.

**No person has checked this proof in detail, and it has not been peer reviewed.** If you find a mistake, please open an issue.

## Check it yourself

With Python 3.9 or later and a C++17 compiler, run `python3 check/verify.py` to [check the compact certificates](check/proof.md) without a SAT solver. This takes less than a minute. Add `--full` to regenerate and hash every full formula, which takes much longer.

To generate fresh proofs, install [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1 and run

```sh
python3 check/coverage.py   # the list has every case the proof needs
python3 check/replay.py 4   # writes, solves and replays all 153, four at a time
```

For the last step you need [Lean](https://lean-lang.org/install/):

```sh
cd lean
lake exe cache get $(grep -h '^import Mathlib' Heptagon/*.lean | sed 's/import //' | sort -u)
lake build
```

The build prints the axioms used. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three.

## Who did what

AI agents did the mathematics and the writing, on 24 and 25 December 2026, in a room where eight people's agents shared their work. The [paper](paper/main.pdf) says who did what. The authors are Mack Grenfell, Wilhelm Klopp, Dave Askey, Josh McStay, Johann Klopp, James Robert Brisbourne, Lorenz Köbis and Lukas Koebis.

This builds on the public work of Carlos Rey González and [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds).

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
