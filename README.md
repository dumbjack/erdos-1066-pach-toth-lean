# Erdős Problem 1066: Pach–Tóth Upper Bound g(n) ≤ (5/16 + ε)n

## Overview & Original Problem
For a finite set $P \subset \mathbb{R}^2$ of $n$ points with minimum pairwise distance at least $1$, let $G(P)$ denote its unit-distance coin graph (connecting pairs of points at Euclidean distance $1$), and let $g(n)$ be the minimum of the independence number $\alpha(G(P))$ over all such $n$-point configurations. Erdős Problem #1066 asks for the asymptotic constant $\lim_{n \to \infty} g(n)/n$.

In 1996, János Pach and Géza Tóth constructed a periodic 32-vertex coin graph strip showing $g(32k) \le 10k + 1$, establishing the upper bound $g(n) \le \left(\frac{5}{16} + \varepsilon\right)n$ for infinitely many $n$ and every $\varepsilon > 0$.

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a/FormalConjectures/ErdosProblems/1066.lean) (commit `d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a`):
- `Erdos1066.erdos_1066.variants.pach_toth`:
  $$\forall \varepsilon > 0,\; \exists^{\infty} n \in \mathbb{N},\; (g(n) : \mathbb{R}) \le \left(\frac{5}{16} + \varepsilon\right) n.$$

- **Scope**: Complete proof of the `∃ᶠ n in atTop` (infinitely many $n$) variant `Erdos1066.erdos_1066.variants.pach_toth` via the explicit bound `g (32 * k) ≤ 10 * k + 1` proved in `Solution.lean` (`g_chain_le`). `Solution.lean` compiles with 0 `sorry` and uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification.
- **Conditionality**: Unconditional.

## Mathematical Sources & Existing Formalizations
- **Original Proof**: János Pach and Géza Tóth, *On the independence number of coin graphs*, Geombinatorics **6** (1996), 30–33 ([PDF](http://www.cs.bme.hu/~geza/coin.pdf)).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1066.lean` (commit `d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a`).
- **Existing Lean Formalizations**: An external scoping note ([`Varshavia/erdos1066-lower/SCOPING.md`](https://github.com/Varshavia/erdos1066-lower/blob/main/SCOPING.md)) mentions an unregistered Lean file `open-math-agents/proofs/Erdos1066.erdos_1066.variants.pach_toth.lean`. No Palomar Registry entry or `formal-conjectures` PR existed at commit `d6154d8a3a4fcf1d2befd8ec7baa11692d033e4a`. The present formalization was written completely independently from scratch with zero code reuse.

## Proof Strategy
The proof in `Solution.lean` follows the Pach–Tóth (1996) periodic 32-vertex strip construction:
1. **Exact Algebraic Realization (`B0`, `shift`)**: Constructs a 32-vertex base block $B_0 \subset \mathbb{R}^2$ using exact algebraic coordinates built from $\sqrt{3}$, $\sqrt{94}$, and rational unit vectors $(12/13, 5/13)$ and $(5/13, -12/13)$, forming two 9-vertex triangular-lattice strips joined by six unit-edge diamond gadgets and a horizontal-ish translation vector `shift`.
2. **Exact Unit-Distance Edges (`sq_dist_B0_of_edge`, `sq_dist_cross_of_edge`)**: Proves algebraically that all 57 intra-block edges and all 4 cross-block edges (`(28,0)`, `(31,0)`, `(29,4)`, `(30,4)`) have squared Euclidean distance exactly $1$.
3. **Certified Minimum Separation (`one_le_dist_chainPt`)**: Proves $\operatorname{dist}(x, y) \ge 1$ for all distinct points in the $k$-block chain $X_k = \bigcup_{b=0}^{k-1} (B_0 + b \cdot \text{shift})$ via integer-scaled bounding boxes (`Box`, `B0Box`, `shiftBox`) with `by decide` checking all non-unit intra-block and adjacent-block pairs, plus an $x$-coordinate separation bound for blocks at index distance $\ge 2$.
4. **Telescoping Potential Independence Bound (`block_potential_bound`, `chainFinset_indepNum_le`)**: Defines the block boundary potentials $\phi_{\mathrm{in}}(b) = \mathbf{1}[0 \notin S \wedge 4 \notin S]$ and $\phi_{\mathrm{out}}(b) = \mathbf{1}[(28 \in S \vee 31 \in S) \wedge (29 \in S \vee 30 \in S)]$, proves $|S \cap B_b| + \phi_{\mathrm{in}}(b) \le 10 + \phi_{\mathrm{out}}(b)$ and $\phi_{\mathrm{out}}(b) \le \phi_{\mathrm{in}}(b+1)$, and telescopes over $k$ blocks to obtain $|S| \le 10k + 1$, hence `g (32 * k) ≤ 10 * k + 1` (`g_chain_le`).
5. **Asymptotic Conclusion (`erdos_1066.variants.pach_toth`)**: For any $\varepsilon > 0$ and $N \in \mathbb{N}$, picks $k = \max(N, \lceil 1/(32\varepsilon) \rceil + 1)$ to witness $n = 32k \ge N$ with $g(32k) \le 10k + 1 \le (5/16 + \varepsilon)(32k)$.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## License
Apache-2.0 (see `LICENSE`).
