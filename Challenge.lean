module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace SimpleGraph

/-- A unit distance graph in ℝ²:
A graph where the vertices V are a collection of points in ℝ² and there is
an edge between two points if and only if the distance between them is 1. -/
def UnitDistancePlaneGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm.symm x y := by simp [dist_comm]

end SimpleGraph

open Filter SimpleGraph

namespace Erdos1066

/-- $g(n)$: the largest $m$ such that, for every set $X$ of $n$ points of $\mathbb{R}^2$ with any
two distinct points at distance at least $1$, the graph on $X$ joining points at distance exactly
$1$ has an independent set with at least $m$ vertices. The set of such $m$ contains $0$ and is
bounded by $n$, so `sSup` is a true maximum. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), X.card = n →
    (X : Set (EuclideanSpace ℝ (Fin 2))).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      m ≤ (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).indepNum}

/--
Pach and Tóth (1996) proved the upper bound $g(n) \leq \frac{5}{16}n$ (stated here as
$g(n) \leq (\frac{5}{16} + \varepsilon)n$ for infinitely many $n$, for every $\varepsilon > 0$).
-/
theorem erdos_1066.variants.pach_toth :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n := by
  sorry

end Erdos1066
