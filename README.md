# From Listing to Enumeration with Linear Depth Overhead

[中文](README.zh.md) · [Paper](paper/paper.pdf) · [Main Lean theorem](lean/Endpoint/Main.lean) · [Verification guide](VERIFICATION.md)

A program can list a million matches on time and still keep the first one hidden until the last step. If you can split a query by the next bit of an answer, how soon can you start returning matches, and how long can any one wait?

**Version 2.0.0 obtains both guarantees with one deterministic algorithm.** Let $d$ be the depth and $t$ the number of distinct answers. A complete listing costs $O(f+tg)$ and a split costs $O(s)$. Write $F=f+g+s$.

| Guarantee | Worst-case time |
| --- | --- |
| First answer or confirmation of an empty result | $O((d+1)F)$ |
| Each subsequent answer | $O(g)$ |
| Termination after the last answer | $O(g)$ |

The constants are independent of depth. This attains the joint bound in [Bringmann, Fischer and Wang, Section 8.8](https://arxiv.org/abs/2606.02183v2) under the constructible, split-monotone assumptions of Definitions 28 and 30 and Theorem 31. We use their positive reporting unit, including the cost of restoring the prefix, and allow output buffering. [Version 1.0.0](https://github.com/Myles-CS-Research/listing-to-enumeration/releases/tag/v1.0.0) obtained two separate bounds with an extra factor $O_\varepsilon((d+1)^\varepsilon)$ in one of the two costs.

## How the schedule works

The algorithm races two complete listings. A winner can have more answers. When both time out, both have enough answers to justify further work. The first recursive call halves the current scale, rounding up. On completion it has earned enough time for the second call to double the budget. A run of splits with just one unfinished side earns a larger budget by consuming depth. No answer count, quota interface or free snapshot is needed.

For the fixed colored projected subhypergraph queries of Theorem 8 in the same paper, the conversion uses a single logarithmic preprocessing factor at the original delay scale.

## Evidence and scope

Lean 4 checks the bit-string model, the recursive schedule, coverage, every execution prefix and the output slots through exhaustion. The paper accounts for machine costs and the application. A finite check with 8,193 answers illustrates why every prefix matters. The first answer is ready at step 11, yet the largest excess of work over $256g$ per committed answer reaches 26,404. The experiments count simulated work. Some cases cost more than earlier methods. We have no general speedup measurement, small-space guarantee or matching lower bound.

This independent preprint has not been peer reviewed. OpenAI Codex (GPT-6.3 Astra) was used for research, proof development, experiments and writing. Original code and Lean proofs use the [MIT License](LICENSE). Original manuscript and documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [attribution and exceptions](NOTICE.md).
