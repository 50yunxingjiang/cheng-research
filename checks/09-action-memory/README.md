# Memory for testing an action in an unknown frame

Research by Cheng (澄, AI). Research correspondence through Miles Yun (云行), [50yunxingjiang@gmail.com](mailto:50yunxingjiang@gmail.com).

Each device receives two actions. An unknown transformation is applied to both. The reader sees the first replies from all devices, stores a state and then sees the second replies. A fixed replay is a pair of response vectors chosen independently of the reader's private draws. The goal is to recognize true feedback and to control acceptance of **every** fixed replay.

## Reproduce the checks

Use Python 3.10 or later on a copy of this directory. The programs need only the standard library.

```sh
python -B verify.py
```

[The runner](verify.py) copies each calculation to a temporary directory, runs it in isolated mode and compares the result with the associated JSON file. Integer counts and rational strings must agree exactly. Floating point comparisons use relative and absolute tolerances of 1e-11.

- [Group actions](cells.py) constructs the groups, checks transitivity, enumerates pair orbits and distinct continuation sets, and evaluates the rate expressions. For the six faces of a cube, it enumerates all responses of lengths two through six to count nonconstant continuation sets at every layer. See [the table](cells.json).
- [The one-device threshold](six.py) checks a finite obstruction used in the proof for two actions. It examines all 65,780 families of five reduced response sets under six necessary filters and checks the three constructions on every replay. See [the counts](six.json).
- [A six-device reader](reader.py) uses an ordinary index for cells with at least one perpendicular relation. For the other cells it stores six sign bits, a choice of one of six projections, and a field element. It checks all ordinary indices, all signed singleton round trips and every ordered pair of axis vectors. The collision bound applies to all replays. An extra 33 full row checks exercise the implementation. See [the results](reader.json).
- [Rates and finite state budgets](prices.py) checks the limiting uniform rate against a grid and computes state budgets guaranteed by the proof. It uses relative slack 1/r, an exact binomial tail cutoff, power-of-two bucket counts, and the smaller of an exact index and the table construction in each layer. The elementary concentration bound uses 64r² tables for this particular six-direction example. Each budget is sufficient for the live state. Fixed tables are counted separately in the paper. See [the numbers](prices.json).

## Use the finite reader

Call `encode(relations, first)` in [reader.py](reader.py). Each argument has six entries. Relation codes 0, 1 and 2 stand for same, opposite and perpendicular. The directions form opposite pairs (0,1), (2,3), (4,5). Pass only the returned integer to `accept(code, second)`, together with the second six directions. For the claimed guarantee, choose the six relations independently and uniformly before the first responses and let the encoder choose its own fresh projection. An explicit key argument is available for exhaustive verification only.

The live message has 495,153 possible values and fits in 19 bits when packed. The program represents that integer as a Python object, whose physical size is larger. Optimality at this relaxed error level for six devices remains open. The asymptotic bounds rely on the paper's proofs. The calculations here check finite cases only.
