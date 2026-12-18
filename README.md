# Ramsey multiplicity of $K_5$ using a weighted Cayley graph on $\mathbb{Z}_2^9$

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(0%20sorry)-blue)](RamseyC5Audit.lean)
[![Exact 256-bit C++](https://img.shields.io/badge/Verification-Exact%20256--bit%20Integer-brightgreen)](verify_c5_exact.cpp)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Pranav Bijwe  
**Date:** December 17, 2026

## Benchmark context

**18 December 2026.** The comparison below is with the particular construction of Even-Zohar and Feinstein. Stronger bounds for the unrestricted constant were public before this repository appeared. For example, the [13 December Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000038&version=1) reports an upper bound below **0.001648779435**. The [Optimization Problems table for 89b](https://teorth.github.io/optimizationproblems/constants/89b.html) lists other constructions and their review status. Smaller upper bounds are stronger.

## Comparison with the 1,024-part construction

Following Chaim Even-Zohar and Noam Feinstein (*Improved Constructions for Ramsey Multiplicities*, `arXiv:2612.16697v1`, December 2026), we construct a **smaller** weighted Cayley graph $W_{512}$ on $\mathbb{Z}_2^9$ ($N = 512$, **half** the group size of Even-Zohar & Feinstein's $W'_{1024}$ on $\mathbb{Z}_2^{10}$) whose exact 5-clique Ramsey multiplicity strictly improves upon $W'_{1024}$ — and even strictly beats the continuous 3-parameter optimum of $W'_{1024}$:

| Construction | Group | Exact Rational $c_5(W)$ | Decimal Value |
|---|---|---|---:|
| Even-Zohar & Feinstein $W'_{1024}$ (`arXiv:2612.16697v1`) | $\mathbb{Z}_2^{10}$ ($N=1024$) | $\frac{5541806262732592411204248522087079322039}{33554432 \cdot 10^{35}}$ | $0.001651586968521056\ldots$ |
| Continuously optimized $W'_{1024}$ | $\mathbb{Z}_2^{10}$ ($N=1024$) | — | $0.001651586892692\ldots$ |
| **This work: $W_{512}$ (all-same-character $\mathbb{Z}_2$ split)** | **$\mathbb{Z}_2^9$ ($N=512$)** | **$\frac{692723903062885032489541639}{4194304 \cdot 10^{23}}$** | **$0.001651582486779415\ldots$** |

**Exact gain:** $c_5(W'_{1024}) - c_5(W_{512}) = 4.48174164\ldots \times 10^{-9} > 0$, proving:
$$c_5 \;\le\; c_5(W_{512}) \;<\; 0.0016515825 \;<\; 0.001651587.$$

## Mathematical Construction

Start from $H_{256} = M_4 \otimes M_4 \otimes M_4 \otimes K_4$ on $\mathbb{Z}_2^8$ and its 33 special generators $A, B, C = C_{01} \cup C_{10} \cup C_{11} \subset H_{256}$ as defined in Even-Zohar & Feinstein (`arXiv:2612.16697v1`). Instead of splitting $A$ and $C_{01}, C_{10}, C_{11}$ along three distinct characters of $\mathbb{Z}_2^2$ ($N = 1024$), lift to $G = \mathbb{Z}_2^8 \times \mathbb{Z}_2 \cong \mathbb{Z}_2^9$ ($N = 512$) and split **all** of $A$ and $C$ along the **same** single $\mathbb{Z}_2$ character:
- $p(g, h) = (1,\, \tfrac{257}{500})$ for $g \in A$,
- $p(g, h) = (\tfrac{769}{1250},\, \tfrac{769}{1250})$ for $g \in B$,
- $p(g, h) = (1,\, \tfrac{4027}{5000})$ for $g \in C_{01} \cup C_{10} \cup C_{11}$,
- $p(g, h) = \mathbf{1}[g \in H_{256}]$ otherwise (with $p(0) = 0$).

Why this beats $W'_{1024}$: aligning all split generators on a single $\mathbb{Z}_2$ character raises $K_5$ by $+1.780 \times 10^{-7}$ while lowering the complementary $A_5$ density by $-1.825 \times 10^{-7}$ due to constructive interference of odd-cycle Fourier biases across $A \cup C$.

## Repository Contents
- `cand512_samechar.txt` — Exact rational weights on $\mathbb{Z}_2^9$ ($N = 512$, multiples of $1/5000$).
- `W1024_baseline.txt` — Exact rational weights of Even-Zohar & Feinstein's $W'_{1024}$ ($N = 1024$) for direct comparison.
- `verify_c5_exact.cpp` — Standalone zero-dependency C++17 verifier using exact 256-bit unsigned integer arithmetic (direct ordered and unordered 4-tuple sums, zero floating point, zero WHT/CRT shortcuts; runs in `~0.15s`).
- `RamseyC5Audit.lean` — Self-contained Lean 4.37.0 proof (no Mathlib, zero `sorry`, zero custom axioms) formally verifying weight bounds, symmetry, origin-fixing invariance, disjointness of the 33 special generators, and the exact rational inequality $c_5(W_{512}) < c_5(W'_{1024})$.

## Independent Reproduction

### 1. Exact 256-Bit Integer Verification (`~0.15 seconds`)
```bash
c++ -O3 -std=c++17 -pthread verify_c5_exact.cpp -o verify_c5_exact
./verify_c5_exact
```

### 2. Lean 4.37.0 Kernel Verification (`~1 second`)
```bash
lean RamseyC5Audit.lean
```

## Methodology, AI Disclosure & Acknowledgments

In accordance with arXiv and standard mathematical research transparency conventions (where AI systems are transparently disclosed and credited rather than listed as co-authors, and the human author takes full scholarly responsibility):

- **Human direction & authorship:** Pranav Bijwe conceived the research effort, designed the hybrid discovery-and-verification workflow, and assumes full responsibility for all claims in this repository.
- **Exploratory search & candidate discovery:** **DeepSeek (`deepseek-v4.1-flash`)** (via OpenCode) built the fast C++ gradient/CRT optimization pipeline over weighted Cayley graphs on $\mathbb{Z}_2^k$ and discovered the $N = 512$ ($\mathbb{Z}_2^9$) all-same-character split improving upon $W'_{1024}$.
- **Orchestration, independent zero-trust verification & formalization:** **Google Antigravity (Gemini / Neon)** orchestrated the search, conducted a blind first-principles audit of Even-Zohar & Feinstein's graphon definitions, authored the standalone 256-bit exact integer verifier (`verify_c5_exact.cpp`), stress-tested continuous optimization of $W'_{1024}$, and authored the self-contained Lean 4.37.0 formalization (`RamseyC5Audit.lean`).

**Verification principle:** No claim in this repository relies on LLM authority. Every inequality is verified deterministically by exact 256-bit integer arithmetic (`~0.15s`) and the Lean 4.37.0 kernel (`~1s`).

## Reference
- C. Even-Zohar and N. Feinstein, *Improved Constructions for Ramsey Multiplicities*, `arXiv:2612.16697v1` [math.CO], December 2026.
