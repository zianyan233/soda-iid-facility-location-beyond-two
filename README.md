# Beyond two for online facility location with a known i.i.d. prior

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741780)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Kaplan–Naori–Raz, SODA 2023, §7, final question](https://arxiv.org/pdf/2207.08783v2#page=23). No randomized algorithm attains two in expected cost even with the prior and horizon known, uniform fees and every point available. Lean proves a strict finite gap for mixtures of causal policies. The family-specific limiting ratio above 2.00009 and the transfer to random order are paper results. The optimal universal ratio is not determined.

[Kaplan–Naori–Raz，SODA 2023，§7 末问](https://arxiv.org/pdf/2207.08783v2#page=23)。已知先验及轮数、统一开费、全空间可开设时，随机算法也无法达到二倍期望成本保证。Lean 证明因果策略有限混合的严格间隔；该实例族极限比超过 2.00009 及向随机序的转移为纸面证明。未确定全模型最优比。

## Verification

Lean 4.36.0 + Mathlib, 14 standard-axiom reports. Atlas.metric, online, frequent, feasible, offlineTotal, optimal and randomized cover the finite construction, stream counting and strict comparison with the offline minimum. The random-tape interpretation, asymptotic evaluation and random-order corollary are on paper. Independent finite metric checks and rational arithmetic in check.py.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Haim Kaplan, David Naori and Danny Raz, SODA 2023, pp. 1523–1544](https://doi.org/10.1137/1.9781611977554.ch56)
- [Author version §7, p. 23, final question](https://arxiv.org/pdf/2207.08783v2#page=23)
- [Model and Theorem 5.1, p. 19](https://arxiv.org/pdf/2207.08783v2#page=19)
- [Huang and Jiang, random-order upper bound and restricted lower bounds](https://arxiv.org/abs/2607.10564)
- [Peng and Tang, different candidate-set and opening-cost models](https://arxiv.org/abs/2607.22496)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
