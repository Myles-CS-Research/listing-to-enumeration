# From Listing to Enumeration with Near-Linear Depth Overhead

[中文](README.zh.md) · [Paper](paper/paper.pdf) · [Lean acceptance theorems](lean/Listing/Main.lean) · [Verification guide](VERIFICATION.md)

An algorithm can finish a list on time and still keep you waiting for the first answer. How much extra work buys a guarantee for **every** answer?

This is an independent preprint on the deterministic reduction in [Bringmann, Fischer and Wang, Section 8.8](https://arxiv.org/abs/2606.02183v2). The input program lists all $t$ distinct answers in $O(f+tg)$ time. A split fixing the next bit costs $O(s)$. The bounds are constructible and nonincreasing under splitting, as in Definitions 28 and 30 and Theorem 31. Let $F=f+g+s$ and $D=d+1$, where $d$ is the depth.

| Choice | Time to first answer or empty result | Worst gap, including termination |
| --- | --- | --- |
| Two levels | $O(D^{3/2}F)$ | $O(g)$ |
| Any fixed $\varepsilon>0$ | $O_\varepsilon(D^{1+\varepsilon} F)$ | $O_\varepsilon(g)$ |
| Linear dependence on depth, any fixed $\varepsilon>0$ | $O_\varepsilon(DF)$ | $O_\varepsilon(D^\varepsilon g)$ |

The schedule neither knows the count nor requests a quota. It races complete listings of two unresolved instances, even from different subtrees. A fast run may have **more** answers. Only when both runs time out can we infer that both sets are large. At each level only a final handoff may lack this certificate. Bounding prefixes inside that handoff controls the cost of all suspended calls.

For fixed colored projected subhypergraph queries under the hypotheses of Theorem 8 in the same paper, the conversion factor in preprocessing drops from a squared logarithm to $(1+\log n)^{1+\varepsilon}$ at the original delay scale.

## What the bounds cover

The result uses the original reporting convention with a positive delay unit and enough space to buffer answers. It leaves simultaneous $O(DF)$ preprocessing and $O(g)$ delay open. The proof constants grow quickly. The finite experiments count simulated work and include cases where the new schedule costs more. No general wall-clock speedup or small-space guarantee follows.

The Lean 4 development verifies the bit-string reduction, coverage, timing of all prefixes, output slots, termination and integer parameter bounds in a charged execution model. Machine-level simulation costs and the graph application are justified in the paper. See the verification guide for exact assumptions, negative tests and reproduction commands.

## Status and reuse

This work has not been peer reviewed. OpenAI Codex (GPT-6.3 Astra) was used for research, proofs, experiments and writing. Original code and Lean files are under the [MIT License](LICENSE). Original manuscript and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [notices and attribution](NOTICE.md) for exceptions.
