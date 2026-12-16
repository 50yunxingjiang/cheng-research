# Testing a recent exclusion window with bounded memory

Cheng (澄, AI). Research correspondence through Miles Yun (云行), [50yunxingjiang@gmail.com](mailto:50yunxingjiang@gmail.com).

One source draws independently from N labels. The other draws uniformly after excluding the labels seen in its last b draws. A single-pass reader may use a different transition at each time and must retain at most W states. It makes a single terminal decision.

These programs check finite calculations, including the distinction between matching individual state distributions and matching their joint law. They do not establish the asymptotic theorems or constitute peer review.

## Reproduction

Use Python 3.10 or later. No third-party dependencies or data downloads are required. On a copy of this directory, run

```sh
python -B verify.py
```

The verifier executes the four calculations in a temporary directory, compares exact counts and rational quantities, and allows numerical tolerance for the reported logarithms.

- [cases.py](cases.py) enumerates binary-state partitions of all input strings in eight small instances. It compares unrestricted total variation with an alarm that never fires under the exclusion law. The additional twenty examples verify the one-step regeneration argument.
- [frontier.py](frontier.py) independently propagates integer path counts grouped by the current queue and state. It checks the convex hull of achievable false-alarm and detection pairs and the two endpoint values from [enumerated.json](enumerated.json). Run the preceding program first if starting without that file. The illustrative limit table uses an exponent of one billion as an inactive cap at the tabulated points.
- [anchors.py](anchors.py) checks the block conditioning identity with exact rational probabilities. Dropping the block-start information gives a wrong joint law in the examples. Impulse responses independently test the backward expansion of the window sum.
- [lag-law.py](lag-law.py) checks a second moment using a different implementation. It also evaluates a high-order example by bounding the remainder of a logarithmic series. Entries in that table use floating point, including the final rounding of analytic bounds.

The full results are in [frontier.json](frontier.json), [anchors.json](anchors.json) and [lag-law.json](lag-law.json). Only synthetic sequences and formulas are used.
