# Two sampling steps

An ordered list is shown one entry per day. How quickly can every reader see all entries if they visit each day or at a fixed longer interval? The schedule is shared by all readers and does not remember visitors.

## Try seven entries

Use Python 3.12 and the standard library. Work in this directory.

```python
from equal_step import schedule
window, period, item = schedule(7)
assert (window, period) == (8, 147)
for step in (1, 7, 8):
    print(step, [item(i * step) for i in range(8)])
```

The first two lines each contain all seven entries. The third is a counterexample to assuming the guarantee extends to a different visit interval. Days and entries are numbered from zero.

```text
1 [0, 4, 1, 6, 3, 0, 5, 2]
7 [0, 2, 5, 1, 3, 6, 2, 4]
8 [0, 0, 0, 0, 0, 0, 0, 0]
```

## Reproduce the finite checks

```sh
python -B schedules.py
python -B shorter.py
python -B equal_step.py
```

Keep assertions enabled. The checked outputs are included. No account, API or solver is needed.

- `schedules.py` checks coverage and balance for general steps. Its strict option supplies a construction, which need not have shortest period.
- `shorter.py` tests the modular-inverse construction and enumerates small double periods. Its intermediate templates do not implement all cases of Theorem 3.
- `equal_step.py` implements the shortest balanced period with no immediate repetitions for steps 1 and n. It checks the transition graphs, enumerates five-color supports and performs an exact-cover search. It verifies the 150-day example directly.

For n at least 4, the minimum window is n + 1. The shortest period is q times n squared. The factor q equals 2 for even n, 3 for odd n at least 7 with n not congruent to 2 modulo 3, 5 for odd n at least 11 with n congruent to 2 modulo 3, and 6 for n = 5. For n = 3 the window is 5 and the period is 9. For n = 2 the conditions conflict.

## 中文说明

日序从 0 开始。七个条目同时照顾每天来和每周固定一天来的读者，八次以内都能看齐。如果改成每八天来一次，从第零天开始会连续 21 次看到同一个条目。上面的三个程序分别核对一般构造、模逆元构造和等步长时的最短周期。要直接生成后者，用 `equal_step.schedule(n)`。这只保证展示机会，未假定实际阅读或兴趣。
