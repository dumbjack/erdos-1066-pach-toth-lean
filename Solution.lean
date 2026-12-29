module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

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

end Erdos1066

end

namespace Erdos1066.PachTothProof

open Filter SimpleGraph

/-! ### 1. Planar Euclidean helpers -/

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def pt (p : ℝ × ℝ) : Pt :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]

private lemma dist_pt_sq (p q : ℝ × ℝ) :
    dist (pt p) (pt q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_pt_eq_one {p q : ℝ × ℝ}
    (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1) :
    dist (pt p) (pt q) = 1 := by
  have hsq : dist (pt p) (pt q) ^ 2 = 1 := by rw [dist_pt_sq, h]
  have hnn : 0 ≤ dist (pt p) (pt q) := dist_nonneg
  nlinarith

private lemma one_le_dist_pt {p q : ℝ × ℝ}
    (h : 1 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :
    1 ≤ dist (pt p) (pt q) := by
  have hsq : 1 ≤ dist (pt p) (pt q) ^ 2 := by rw [dist_pt_sq]; exact h
  have hnn : 0 ≤ dist (pt p) (pt q) := dist_nonneg
  nlinarith

/-! ### 2. Exact algebraic construction of the 32-vertex periodic Pach–Tóth block -/

noncomputable def s3 : ℝ := Real.sqrt 3
noncomputable def s94 : ℝ := Real.sqrt 94

private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s94_sq : s94 ^ 2 = 94 := Real.sq_sqrt (by norm_num)
private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
private lemma s94_pos : 0 < s94 := Real.sqrt_pos.mpr (by norm_num)

private lemma s3_bounds : (173205 : ℝ) / 100000 ≤ s3 ∧ s3 ≤ (173206 : ℝ) / 100000 := by
  constructor <;> nlinarith [s3_sq, s3_pos]

private lemma s94_bounds : (969535 : ℝ) / 100000 ≤ s94 ∧ s94 ≤ (969536 : ℝ) / 100000 := by
  constructor <;> nlinarith [s94_sq, s94_pos]

noncomputable def c1 : ℝ := 12 / 13
noncomputable def s1 : ℝ := 5 / 13
noncomputable def c2 : ℝ := 5 / 13
noncomputable def s2 : ℝ := -12 / 13
noncomputable def c5 : ℝ := 5 * s3 / 13
noncomputable def s5 : ℝ := s94 / 13
noncomputable def s6 : ℝ := s94 / 26 - 8 * s3 / 39
noncomputable def c6 : ℝ := Real.sqrt (1 - s6 ^ 2)

private lemma u1_unit : c1 ^ 2 + s1 ^ 2 = 1 := by norm_num [c1, s1]
private lemma u2_unit : c2 ^ 2 + s2 ^ 2 = 1 := by norm_num [c2, s2]
private lemma u5_unit : c5 ^ 2 + s5 ^ 2 = 1 := by
  have h3 := s3_sq; have h94 := s94_sq
  unfold c5 s5; nlinarith

private lemma s6_bounds : (1760 : ℝ) / 100000 ≤ s6 ∧ s6 ≤ (1761 : ℝ) / 100000 := by
  have h3 := s3_bounds; have h94 := s94_bounds
  unfold s6; constructor <;> linarith

private lemma one_sub_s6_sq_pos : 0 < 1 - s6 ^ 2 := by
  have h := s6_bounds; nlinarith

private lemma c6_sq : c6 ^ 2 = 1 - s6 ^ 2 :=
  Real.sq_sqrt (le_of_lt one_sub_s6_sq_pos)

private lemma c6_pos : 0 < c6 := Real.sqrt_pos.mpr one_sub_s6_sq_pos

private lemma u6_unit : c6 ^ 2 + s6 ^ 2 = 1 := by linarith [c6_sq]
private lemma u7_unit : c6 ^ 2 + (-s6) ^ 2 = 1 := by linarith [c6_sq]

private lemma c6_bounds : (99984 : ℝ) / 100000 ≤ c6 ∧ c6 ≤ (99985 : ℝ) / 100000 := by
  have hs := s6_bounds; have hsq := c6_sq; have hp := c6_pos
  constructor <;> nlinarith

/-- Diamond helper: given base `u` and unit direction `(dx, dy)`, produces the two inner
vertices `v1, v2` and tip `w = u + √3 (dx, dy)` of a unit-edge diamond. -/
noncomputable def dV1 (u : ℝ × ℝ) (dx dy : ℝ) : ℝ × ℝ :=
  (u.1 + s3 / 2 * dx - dy / 2, u.2 + s3 / 2 * dy + dx / 2)

noncomputable def dV2 (u : ℝ × ℝ) (dx dy : ℝ) : ℝ × ℝ :=
  (u.1 + s3 / 2 * dx + dy / 2, u.2 + s3 / 2 * dy - dx / 2)

noncomputable def dTip (u : ℝ × ℝ) (dx dy : ℝ) : ℝ × ℝ :=
  (u.1 + s3 * dx, u.2 + s3 * dy)

private lemma dV1_dist_u (u : ℝ × ℝ) {dx dy : ℝ} (h : dx ^ 2 + dy ^ 2 = 1) :
    (u.1 - (dV1 u dx dy).1) ^ 2 + (u.2 - (dV1 u dx dy).2) ^ 2 = 1 := by
  simp only [dV1]; have h3 := s3_sq; nlinarith [sq dx, sq dy, sq s3]

private lemma dV2_dist_u (u : ℝ × ℝ) {dx dy : ℝ} (h : dx ^ 2 + dy ^ 2 = 1) :
    (u.1 - (dV2 u dx dy).1) ^ 2 + (u.2 - (dV2 u dx dy).2) ^ 2 = 1 := by
  simp only [dV2]; have h3 := s3_sq; nlinarith [sq dx, sq dy, sq s3]

private lemma dV1_dist_dV2 (u : ℝ × ℝ) {dx dy : ℝ} (h : dx ^ 2 + dy ^ 2 = 1) :
    ((dV1 u dx dy).1 - (dV2 u dx dy).1) ^ 2 + ((dV1 u dx dy).2 - (dV2 u dx dy).2) ^ 2 = 1 := by
  simp only [dV1, dV2]; nlinarith

private lemma dV1_dist_tip (u : ℝ × ℝ) {dx dy : ℝ} (h : dx ^ 2 + dy ^ 2 = 1) :
    ((dV1 u dx dy).1 - (dTip u dx dy).1) ^ 2 + ((dV1 u dx dy).2 - (dTip u dx dy).2) ^ 2 = 1 := by
  simp only [dV1, dTip]; have h3 := s3_sq; nlinarith [sq dx, sq dy, sq s3]

private lemma dV2_dist_tip (u : ℝ × ℝ) {dx dy : ℝ} (h : dx ^ 2 + dy ^ 2 = 1) :
    ((dV2 u dx dy).1 - (dTip u dx dy).1) ^ 2 + ((dV2 u dx dy).2 - (dTip u dx dy).2) ^ 2 = 1 := by
  simp only [dV2, dTip]; have h3 := s3_sq; nlinarith [sq dx, sq dy, sq s3]

-- Left strip: v0..v4 and v5..v8
noncomputable def v0 : ℝ × ℝ := (-s3 / 2, -2)
noncomputable def v1 : ℝ × ℝ := (-s3 / 2, -1)
noncomputable def v2 : ℝ × ℝ := (-s3 / 2, 0)
noncomputable def v3 : ℝ × ℝ := (-s3 / 2, 1)
noncomputable def v4 : ℝ × ℝ := (-s3 / 2, 2)
noncomputable def v5 : ℝ × ℝ := (0, -3 / 2)
noncomputable def v6 : ℝ × ℝ := (0, -1 / 2)
noncomputable def v7 : ℝ × ℝ := (0, 1 / 2)
noncomputable def v8 : ℝ × ℝ := (0, 3 / 2)

-- Top-left diamond 8 -> (10, 11) -> 14
noncomputable def v10 : ℝ × ℝ := dV1 v8 c1 s1
noncomputable def v11 : ℝ × ℝ := dV2 v8 c1 s1
noncomputable def v14 : ℝ × ℝ := dTip v8 c1 s1

-- Middle tilted strip along u2 = (c2, s2) with rightward normal p2 = (-s2, c2)
noncomputable def v15 : ℝ × ℝ := (v14.1 + c2, v14.2 + s2)
noncomputable def v17 : ℝ × ℝ := (v14.1 + 2 * c2, v14.2 + 2 * s2)
noncomputable def v20 : ℝ × ℝ := (v14.1 + 3 * c2, v14.2 + 3 * s2)
noncomputable def v23 : ℝ × ℝ := (v14.1 + 4 * c2, v14.2 + 4 * s2)

noncomputable def v19 : ℝ × ℝ :=
  (v14.1 + c2 / 2 - s3 / 2 * s2, v14.2 + s2 / 2 + s3 / 2 * c2)
noncomputable def v22 : ℝ × ℝ :=
  (v14.1 + 3 * c2 / 2 - s3 / 2 * s2, v14.2 + 3 * s2 / 2 + s3 / 2 * c2)
noncomputable def v24 : ℝ × ℝ :=
  (v14.1 + 5 * c2 / 2 - s3 / 2 * s2, v14.2 + 5 * s2 / 2 + s3 / 2 * c2)
noncomputable def v26 : ℝ × ℝ :=
  (v14.1 + 7 * c2 / 2 - s3 / 2 * s2, v14.2 + 7 * s2 / 2 + s3 / 2 * c2)

-- Top-right diamond 19 -> (21, 25) -> 27
noncomputable def v21 : ℝ × ℝ := dV1 v19 c5 s5
noncomputable def v25 : ℝ × ℝ := dV2 v19 c5 s5
noncomputable def v27 : ℝ × ℝ := dTip v19 c5 s5

-- Rightmost two diamonds 26 -> (28, 31) -> 0' and 27 -> (29, 30) -> 4'
noncomputable def v28 : ℝ × ℝ := dV1 v26 c6 s6
noncomputable def v31 : ℝ × ℝ := dV2 v26 c6 s6
noncomputable def v0Next : ℝ × ℝ := dTip v26 c6 s6

noncomputable def v29 : ℝ × ℝ := dV1 v27 c6 (-s6)
noncomputable def v30 : ℝ × ℝ := dV2 v27 c6 (-s6)
noncomputable def v4Next : ℝ × ℝ := dTip v27 c6 (-s6)

-- Period shift vector
noncomputable def shift : ℝ × ℝ := (v0Next.1 - v0.1, v0Next.2 - v0.2)

private lemma v0Next_eq : v0Next = (v0.1 + shift.1, v0.2 + shift.2) := by
  ext <;> simp [shift]

private lemma v4Next_eq : v4Next = (v4.1 + shift.1, v4.2 + shift.2) := by
  have h3 := s3_sq
  ext
  · simp only [v4Next, v0Next, dTip, v27, v26, v19, v14, v4, v0, shift, c5, c2, s2]
    nlinarith
  · simp only [v4Next, v0Next, dTip, v27, v26, v19, v14, v4, v0, shift, s5, s6, c2, s2]
    nlinarith

-- Bottom-left 2-diamond chain 5 -> (9, 12) -> 13 -> (16, 18) -> 23
noncomputable def dx5 : ℝ := v23.1 - v5.1
noncomputable def dy5 : ℝ := v23.2 - v5.2
noncomputable def D2 : ℝ := dx5 ^ 2 + dy5 ^ 2
noncomputable def D5 : ℝ := Real.sqrt D2
noncomputable def h13 : ℝ := Real.sqrt (3 - D2 / 4)

private lemma dx5_eq : dx5 = 12 * s3 / 13 + 20 / 13 := by
  simp only [dx5, v23, v14, dTip, v8, v5, c1, c2]; ring

private lemma dy5_eq : dy5 = 5 * s3 / 13 - 9 / 13 := by
  simp only [dy5, v23, v14, dTip, v8, v5, s1, s2]; ring

private lemma dx5_bounds : (313727 : ℝ) / 100000 ≤ dx5 ∧ dx5 ≤ (313729 : ℝ) / 100000 := by
  rw [dx5_eq]; have h3 := s3_bounds; constructor <;> linarith

private lemma dy5_bounds : (-2614 : ℝ) / 100000 ≤ dy5 ∧ dy5 ≤ (-2612 : ℝ) / 100000 := by
  rw [dy5_eq]; have h3 := s3_bounds; constructor <;> linarith

private lemma D2_bounds : (98431 : ℝ) / 10000 ≤ D2 ∧ D2 ≤ (98433 : ℝ) / 10000 := by
  have hx := dx5_bounds; have hy := dy5_bounds
  unfold D2; constructor <;> nlinarith

private lemma D2_pos : 0 < D2 := by linarith [D2_bounds.1]
private lemma D5_sq : D5 ^ 2 = D2 := Real.sq_sqrt (le_of_lt D2_pos)
private lemma D5_pos : 0 < D5 := Real.sqrt_pos.mpr D2_pos

private lemma D5_bounds : (313737 : ℝ) / 100000 ≤ D5 ∧ D5 ≤ (313741 : ℝ) / 100000 := by
  have h2 := D2_bounds; have hsq := D5_sq; have hp := D5_pos
  constructor <;> nlinarith

private lemma three_sub_D2_pos : 0 < 3 - D2 / 4 := by linarith [D2_bounds.2]
private lemma h13_sq : h13 ^ 2 = 3 - D2 / 4 := Real.sq_sqrt (le_of_lt three_sub_D2_pos)
private lemma h13_pos : 0 < h13 := Real.sqrt_pos.mpr three_sub_D2_pos

private lemma h13_bounds : (73428 : ℝ) / 100000 ≤ h13 ∧ h13 ≤ (73433 : ℝ) / 100000 := by
  have h2 := D2_bounds; have hsq := h13_sq; have hp := h13_pos
  constructor <;> nlinarith

noncomputable def v13 : ℝ × ℝ :=
  ((v5.1 + v23.1) / 2 + h13 * dy5 / D5, (v5.2 + v23.2) / 2 - h13 * dx5 / D5)

noncomputable def u3x : ℝ := (v13.1 - v5.1) / s3
noncomputable def u3y : ℝ := (v13.2 - v5.2) / s3
noncomputable def u4x : ℝ := (v23.1 - v13.1) / s3
noncomputable def u4y : ℝ := (v23.2 - v13.2) / s3

private lemma u3_unit : u3x ^ 2 + u3y ^ 2 = 1 := by
  have hD : D5 ≠ 0 := ne_of_gt D5_pos
  have hs3 : s3 ≠ 0 := ne_of_gt s3_pos
  have hDsq : D5 ^ 2 = dx5 ^ 2 + dy5 ^ 2 := by rw [D5_sq]; rfl
  have hhsq : h13 ^ 2 = 3 - (dx5 ^ 2 + dy5 ^ 2) / 4 := by rw [h13_sq]; rfl
  have h3 := s3_sq
  have hv1 : v13.1 - v5.1 = dx5 / 2 + h13 * dy5 / D5 := by simp only [v13, dx5]; ring
  have hv2 : v13.2 - v5.2 = dy5 / 2 - h13 * dx5 / D5 := by simp only [v13, dy5]; ring
  unfold u3x u3y; rw [hv1, hv2]; field_simp; nlinarith [hDsq, hhsq, h3]

private lemma u4_unit : u4x ^ 2 + u4y ^ 2 = 1 := by
  have hD : D5 ≠ 0 := ne_of_gt D5_pos
  have hs3 : s3 ≠ 0 := ne_of_gt s3_pos
  have hDsq : D5 ^ 2 = dx5 ^ 2 + dy5 ^ 2 := by rw [D5_sq]; rfl
  have hhsq : h13 ^ 2 = 3 - (dx5 ^ 2 + dy5 ^ 2) / 4 := by rw [h13_sq]; rfl
  have h3 := s3_sq
  have hv1 : v23.1 - v13.1 = dx5 / 2 - h13 * dy5 / D5 := by simp only [v13, dx5]; ring
  have hv2 : v23.2 - v13.2 = dy5 / 2 + h13 * dx5 / D5 := by simp only [v13, dy5]; ring
  unfold u4x u4y; rw [hv1, hv2]; field_simp; nlinarith [hDsq, hhsq, h3]

private lemma dTip_v5_eq_v13 : dTip v5 u3x u3y = v13 := by
  have hs3 : s3 ≠ 0 := ne_of_gt s3_pos
  ext <;> simp only [dTip, u3x, u3y] <;> field_simp <;> ring

private lemma dTip_v13_eq_v23 : dTip v13 u4x u4y = v23 := by
  have hs3 : s3 ≠ 0 := ne_of_gt s3_pos
  ext <;> simp only [dTip, u4x, u4y] <;> field_simp <;> ring

noncomputable def v9 : ℝ × ℝ := dV1 v5 u3x u3y
noncomputable def v12 : ℝ × ℝ := dV2 v5 u3x u3y
noncomputable def v16 : ℝ × ℝ := dV1 v13 u4x u4y
noncomputable def v18 : ℝ × ℝ := dV2 v13 u4x u4y

/-- The 32 vertices of block `B_0`. -/
noncomputable def B0 (i : Fin 32) : ℝ × ℝ :=
  match i.val with
  | 0 => v0   | 1 => v1   | 2 => v2   | 3 => v3
  | 4 => v4   | 5 => v5   | 6 => v6   | 7 => v7
  | 8 => v8   | 9 => v9   | 10 => v10 | 11 => v11
  | 12 => v12 | 13 => v13 | 14 => v14 | 15 => v15
  | 16 => v16 | 17 => v17 | 18 => v18 | 19 => v19
  | 20 => v20 | 21 => v21 | 22 => v22 | 23 => v23
  | 24 => v24 | 25 => v25 | 26 => v26 | 27 => v27
  | 28 => v28 | 29 => v29 | 30 => v30 | _ => v31

/-- The `(b, i)` vertex in the periodic chain. -/
noncomputable def blockPt (b : ℕ) (i : Fin 32) : ℝ × ℝ :=
  ((B0 i).1 + (b : ℝ) * shift.1, (B0 i).2 + (b : ℝ) * shift.2)

noncomputable def chainPt (b : ℕ) (i : Fin 32) : Pt := pt (blockPt b i)

/-! ### 3. Exact unit-edge certificates (57 intra-block + 4 cross-block) -/

private lemma dist_shift_inv (a b : ℕ) (i j : Fin 32) :
    ((blockPt a i).1 - (blockPt b j).1) ^ 2 + ((blockPt a i).2 - (blockPt b j).2) ^ 2 =
      ((B0 i).1 - ((B0 j).1 + ((b : ℝ) - (a : ℝ)) * shift.1)) ^ 2 +
      ((B0 i).2 - ((B0 j).2 + ((b : ℝ) - (a : ℝ)) * shift.2)) ^ 2 := by
  simp only [blockPt]; ring

private def sameEdgeList : List (ℕ × ℕ) :=
  [ (0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(7,8),(0,5),(1,5),(1,6),(2,6),(2,7),(3,7),(3,8),(4,8),
    (14,15),(15,17),(17,20),(20,23),(19,22),(22,24),(24,26),
    (14,19),(15,19),(15,22),(17,22),(17,24),(20,24),(20,26),(23,26),
    (8,10),(8,11),(10,11),(10,14),(11,14),
    (5,9),(5,12),(9,12),(9,13),(12,13),
    (13,16),(13,18),(16,18),(16,23),(18,23),
    (19,21),(19,25),(21,25),(21,27),(25,27),
    (26,28),(26,31),(28,31),
    (27,29),(27,30),(29,30),
    (11,15) ]

private def isSameEdge (i j : Fin 32) : Bool :=
  sameEdgeList.any (fun e => (e.1 == i.val && e.2 == j.val) || (e.1 == j.val && e.2 == i.val))

private def isCrossEdge (i j : Fin 32) : Bool :=
  (i.val == 28 && j.val == 0) || (i.val == 31 && j.val == 0) ||
  (i.val == 29 && j.val == 4) || (i.val == 30 && j.val == 4)

private lemma e9_13 : (v9.1 - v13.1) ^ 2 + (v9.2 - v13.2) ^ 2 = 1 := by
  rw [← dTip_v5_eq_v13]; exact dV1_dist_tip v5 u3_unit

private lemma e12_13 : (v12.1 - v13.1) ^ 2 + (v12.2 - v13.2) ^ 2 = 1 := by
  rw [← dTip_v5_eq_v13]; exact dV2_dist_tip v5 u3_unit

private lemma e16_23 : (v16.1 - v23.1) ^ 2 + (v16.2 - v23.2) ^ 2 = 1 := by
  rw [← dTip_v13_eq_v23]; exact dV1_dist_tip v13 u4_unit

private lemma e18_23 : (v18.1 - v23.1) ^ 2 + (v18.2 - v23.2) ^ 2 = 1 := by
  rw [← dTip_v13_eq_v23]; exact dV2_dist_tip v13 u4_unit

private lemma e11_15 : (v11.1 - v15.1) ^ 2 + (v11.2 - v15.2) ^ 2 = 1 := by
  have h3 := s3_sq
  simp only [v11, v15, v14, dV2, dTip, v8, c1, s1, c2, s2]; nlinarith

private lemma sq_dist_stripA_diag (y1 y2 : ℝ) (h : (y1 - y2) ^ 2 = 1 / 4) :
    (-s3 / 2 - 0) ^ 2 + (y1 - y2) ^ 2 = 1 := by
  have h3 := s3_sq; nlinarith

private lemma sq_dist_stripB_step (p : ℝ × ℝ) :
    (p.1 - (p.1 + c2)) ^ 2 + (p.2 - (p.2 + s2)) ^ 2 = 1 := by
  have := u2_unit; nlinarith

private lemma sq_dist_stripB_diag1 (a b : ℝ) :
    (a - (a + c2 / 2 - s3 / 2 * s2)) ^ 2 + (b - (b + s2 / 2 + s3 / 2 * c2)) ^ 2 = 1 := by
  have h3 := s3_sq; have hu := u2_unit; nlinarith [sq c2, sq s2, sq s3]

private lemma sq_dist_stripB_diag2 (a b : ℝ) :
    ((a + c2) - (a + c2 / 2 - s3 / 2 * s2)) ^ 2 + ((b + s2) - (b + s2 / 2 + s3 / 2 * c2)) ^ 2 = 1 := by
  have h3 := s3_sq; have hu := u2_unit; nlinarith [sq c2, sq s2, sq s3]

private lemma sq_dist_B0_part1 (p q : Fin 32)
    (hpq : (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 3) ∨
      (p.val = 3 ∧ q.val = 4) ∨ (p.val = 5 ∧ q.val = 6) ∨ (p.val = 6 ∧ q.val = 7) ∨
      (p.val = 7 ∧ q.val = 8) ∨ (p.val = 0 ∧ q.val = 5) ∨ (p.val = 1 ∧ q.val = 5) ∨
      (p.val = 1 ∧ q.val = 6) ∨ (p.val = 2 ∧ q.val = 6) ∨ (p.val = 2 ∧ q.val = 7) ∨
      (p.val = 3 ∧ q.val = 7) ∨ (p.val = 3 ∧ q.val = 8) ∨ (p.val = 4 ∧ q.val = 8)) :
    ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
  have hfin : ∀ (a b : ℕ) (ha : a < 32) (hb : b < 32), p.val = a → q.val = b →
      ((B0 ⟨a, ha⟩).1 - (B0 ⟨b, hb⟩).1) ^ 2 + ((B0 ⟨a, ha⟩).2 - (B0 ⟨b, hb⟩).2) ^ 2 = 1 →
      ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
    intro a b ha hb hp hq heq
    rw [show p = ⟨a, ha⟩ from Fin.ext hp, show q = ⟨b, hb⟩ from Fin.ext hq]; exact heq
  rcases hpq with
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hfin 0 1 (by omega) (by omega) hp hq (by simp only [B0, v0, v1]; ring)
  · exact hfin 1 2 (by omega) (by omega) hp hq (by simp only [B0, v1, v2]; ring)
  · exact hfin 2 3 (by omega) (by omega) hp hq (by simp only [B0, v2, v3]; ring)
  · exact hfin 3 4 (by omega) (by omega) hp hq (by simp only [B0, v3, v4]; ring)
  · exact hfin 5 6 (by omega) (by omega) hp hq (by simp only [B0, v5, v6]; ring)
  · exact hfin 6 7 (by omega) (by omega) hp hq (by simp only [B0, v6, v7]; ring)
  · exact hfin 7 8 (by omega) (by omega) hp hq (by simp only [B0, v7, v8]; ring)
  · exact hfin 0 5 (by omega) (by omega) hp hq (by dsimp only [B0, v0, v5]; exact sq_dist_stripA_diag (-2) (-3/2) (by norm_num))
  · exact hfin 1 5 (by omega) (by omega) hp hq (by dsimp only [B0, v1, v5]; exact sq_dist_stripA_diag (-1) (-3/2) (by norm_num))
  · exact hfin 1 6 (by omega) (by omega) hp hq (by dsimp only [B0, v1, v6]; exact sq_dist_stripA_diag (-1) (-1/2) (by norm_num))
  · exact hfin 2 6 (by omega) (by omega) hp hq (by dsimp only [B0, v2, v6]; exact sq_dist_stripA_diag 0 (-1/2) (by norm_num))
  · exact hfin 2 7 (by omega) (by omega) hp hq (by dsimp only [B0, v2, v7]; exact sq_dist_stripA_diag 0 (1/2) (by norm_num))
  · exact hfin 3 7 (by omega) (by omega) hp hq (by dsimp only [B0, v3, v7]; exact sq_dist_stripA_diag 1 (1/2) (by norm_num))
  · exact hfin 3 8 (by omega) (by omega) hp hq (by dsimp only [B0, v3, v8]; exact sq_dist_stripA_diag 1 (3/2) (by norm_num))
  · exact hfin 4 8 (by omega) (by omega) hp hq (by dsimp only [B0, v4, v8]; exact sq_dist_stripA_diag 2 (3/2) (by norm_num))

private lemma sq_dist_B0_part2 (p q : Fin 32)
    (hpq : (p.val = 14 ∧ q.val = 15) ∨ (p.val = 15 ∧ q.val = 17) ∨ (p.val = 17 ∧ q.val = 20) ∨
      (p.val = 20 ∧ q.val = 23) ∨ (p.val = 19 ∧ q.val = 22) ∨ (p.val = 22 ∧ q.val = 24) ∨
      (p.val = 24 ∧ q.val = 26) ∨ (p.val = 14 ∧ q.val = 19) ∨ (p.val = 15 ∧ q.val = 19) ∨
      (p.val = 15 ∧ q.val = 22) ∨ (p.val = 17 ∧ q.val = 22) ∨ (p.val = 17 ∧ q.val = 24) ∨
      (p.val = 20 ∧ q.val = 24) ∨ (p.val = 20 ∧ q.val = 26) ∨ (p.val = 23 ∧ q.val = 26)) :
    ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
  have hfin : ∀ (a b : ℕ) (ha : a < 32) (hb : b < 32), p.val = a → q.val = b →
      ((B0 ⟨a, ha⟩).1 - (B0 ⟨b, hb⟩).1) ^ 2 + ((B0 ⟨a, ha⟩).2 - (B0 ⟨b, hb⟩).2) ^ 2 = 1 →
      ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
    intro a b ha hb hp hq heq
    rw [show p = ⟨a, ha⟩ from Fin.ext hp, show q = ⟨b, hb⟩ from Fin.ext hq]; exact heq
  rcases hpq with
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hfin 14 15 (by omega) (by omega) hp hq (by simp only [B0, v15, c2, s2]; ring)
  · exact hfin 15 17 (by omega) (by omega) hp hq (by simp only [B0, v15, v17, c2, s2]; ring)
  · exact hfin 17 20 (by omega) (by omega) hp hq (by simp only [B0, v17, v20, c2, s2]; ring)
  · exact hfin 20 23 (by omega) (by omega) hp hq (by simp only [B0, v20, v23, c2, s2]; ring)
  · exact hfin 19 22 (by omega) (by omega) hp hq (by simp only [B0, v19, v22, c2, s2]; ring)
  · exact hfin 22 24 (by omega) (by omega) hp hq (by simp only [B0, v22, v24, c2, s2]; ring)
  · exact hfin 24 26 (by omega) (by omega) hp hq (by simp only [B0, v24, v26, c2, s2]; ring)
  · exact hfin 14 19 (by omega) (by omega) hp hq (by dsimp only [B0, v19]; exact sq_dist_stripB_diag1 v14.1 v14.2)
  · exact hfin 15 19 (by omega) (by omega) hp hq (by dsimp only [B0, v15, v19]; exact sq_dist_stripB_diag2 v14.1 v14.2)
  · exact hfin 15 22 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag1 (v14.1 + c2) (v14.2 + s2) using 2 <;> simp only [B0, v15, v22] <;> ring)
  · exact hfin 17 22 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag2 (v14.1 + c2) (v14.2 + s2) using 2 <;> simp only [B0, v17, v22] <;> ring)
  · exact hfin 17 24 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag1 (v14.1 + 2 * c2) (v14.2 + 2 * s2) using 2 <;> simp only [B0, v17, v24] <;> ring)
  · exact hfin 20 24 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag2 (v14.1 + 2 * c2) (v14.2 + 2 * s2) using 2 <;> simp only [B0, v20, v24] <;> ring)
  · exact hfin 20 26 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag1 (v14.1 + 3 * c2) (v14.2 + 3 * s2) using 2 <;> simp only [B0, v20, v26] <;> ring)
  · exact hfin 23 26 (by omega) (by omega) hp hq (by convert sq_dist_stripB_diag2 (v14.1 + 3 * c2) (v14.2 + 3 * s2) using 2 <;> simp only [B0, v23, v26] <;> ring)

private lemma sq_dist_B0_part3 (p q : Fin 32)
    (hpq : (p.val = 8 ∧ q.val = 10) ∨ (p.val = 8 ∧ q.val = 11) ∨ (p.val = 10 ∧ q.val = 11) ∨
      (p.val = 10 ∧ q.val = 14) ∨ (p.val = 11 ∧ q.val = 14) ∨ (p.val = 5 ∧ q.val = 9) ∨
      (p.val = 5 ∧ q.val = 12) ∨ (p.val = 9 ∧ q.val = 12) ∨ (p.val = 9 ∧ q.val = 13) ∨
      (p.val = 12 ∧ q.val = 13) ∨ (p.val = 13 ∧ q.val = 16) ∨ (p.val = 13 ∧ q.val = 18) ∨
      (p.val = 16 ∧ q.val = 18) ∨ (p.val = 16 ∧ q.val = 23) ∨ (p.val = 18 ∧ q.val = 23) ∨
      (p.val = 19 ∧ q.val = 21) ∨ (p.val = 19 ∧ q.val = 25) ∨ (p.val = 21 ∧ q.val = 25) ∨
      (p.val = 21 ∧ q.val = 27) ∨ (p.val = 25 ∧ q.val = 27) ∨ (p.val = 26 ∧ q.val = 28) ∨
      (p.val = 26 ∧ q.val = 31) ∨ (p.val = 28 ∧ q.val = 31) ∨ (p.val = 27 ∧ q.val = 29) ∨
      (p.val = 27 ∧ q.val = 30) ∨ (p.val = 29 ∧ q.val = 30) ∨ (p.val = 11 ∧ q.val = 15)) :
    ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
  have hfin : ∀ (a b : ℕ) (ha : a < 32) (hb : b < 32), p.val = a → q.val = b →
      ((B0 ⟨a, ha⟩).1 - (B0 ⟨b, hb⟩).1) ^ 2 + ((B0 ⟨a, ha⟩).2 - (B0 ⟨b, hb⟩).2) ^ 2 = 1 →
      ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
    intro a b ha hb hp hq heq
    rw [show p = ⟨a, ha⟩ from Fin.ext hp, show q = ⟨b, hb⟩ from Fin.ext hq]; exact heq
  rcases hpq with
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ |
    ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hfin 8 10 (by omega) (by omega) hp hq (by dsimp only [B0, v10]; exact dV1_dist_u v8 u1_unit)
  · exact hfin 8 11 (by omega) (by omega) hp hq (by dsimp only [B0, v11]; exact dV2_dist_u v8 u1_unit)
  · exact hfin 10 11 (by omega) (by omega) hp hq (by dsimp only [B0, v10, v11]; exact dV1_dist_dV2 v8 u1_unit)
  · exact hfin 10 14 (by omega) (by omega) hp hq (by dsimp only [B0, v10, v14]; exact dV1_dist_tip v8 u1_unit)
  · exact hfin 11 14 (by omega) (by omega) hp hq (by dsimp only [B0, v11, v14]; exact dV2_dist_tip v8 u1_unit)
  · exact hfin 5 9 (by omega) (by omega) hp hq (by dsimp only [B0, v9]; exact dV1_dist_u v5 u3_unit)
  · exact hfin 5 12 (by omega) (by omega) hp hq (by dsimp only [B0, v12]; exact dV2_dist_u v5 u3_unit)
  · exact hfin 9 12 (by omega) (by omega) hp hq (by dsimp only [B0, v9, v12]; exact dV1_dist_dV2 v5 u3_unit)
  · exact hfin 9 13 (by omega) (by omega) hp hq (by dsimp only [B0]; exact e9_13)
  · exact hfin 12 13 (by omega) (by omega) hp hq (by dsimp only [B0]; exact e12_13)
  · exact hfin 13 16 (by omega) (by omega) hp hq (by dsimp only [B0, v16]; exact dV1_dist_u v13 u4_unit)
  · exact hfin 13 18 (by omega) (by omega) hp hq (by dsimp only [B0, v18]; exact dV2_dist_u v13 u4_unit)
  · exact hfin 16 18 (by omega) (by omega) hp hq (by dsimp only [B0, v16, v18]; exact dV1_dist_dV2 v13 u4_unit)
  · exact hfin 16 23 (by omega) (by omega) hp hq (by dsimp only [B0]; exact e16_23)
  · exact hfin 18 23 (by omega) (by omega) hp hq (by dsimp only [B0]; exact e18_23)
  · exact hfin 19 21 (by omega) (by omega) hp hq (by dsimp only [B0, v21]; exact dV1_dist_u v19 u5_unit)
  · exact hfin 19 25 (by omega) (by omega) hp hq (by dsimp only [B0, v25]; exact dV2_dist_u v19 u5_unit)
  · exact hfin 21 25 (by omega) (by omega) hp hq (by dsimp only [B0, v21, v25]; exact dV1_dist_dV2 v19 u5_unit)
  · exact hfin 21 27 (by omega) (by omega) hp hq (by dsimp only [B0, v21, v27]; exact dV1_dist_tip v19 u5_unit)
  · exact hfin 25 27 (by omega) (by omega) hp hq (by dsimp only [B0, v25, v27]; exact dV2_dist_tip v19 u5_unit)
  · exact hfin 26 28 (by omega) (by omega) hp hq (by dsimp only [B0, v28]; exact dV1_dist_u v26 u6_unit)
  · exact hfin 26 31 (by omega) (by omega) hp hq (by dsimp only [B0, v31]; exact dV2_dist_u v26 u6_unit)
  · exact hfin 28 31 (by omega) (by omega) hp hq (by dsimp only [B0, v28, v31]; exact dV1_dist_dV2 v26 u6_unit)
  · exact hfin 27 29 (by omega) (by omega) hp hq (by dsimp only [B0, v29]; exact dV1_dist_u v27 u7_unit)
  · exact hfin 27 30 (by omega) (by omega) hp hq (by dsimp only [B0, v30]; exact dV2_dist_u v27 u7_unit)
  · exact hfin 29 30 (by omega) (by omega) hp hq (by dsimp only [B0, v29, v30]; exact dV1_dist_dV2 v27 u7_unit)
  · exact hfin 11 15 (by omega) (by omega) hp hq (by dsimp only [B0]; exact e11_15)

private lemma sq_dist_B0_dir (p q : Fin 32) (hpq : (p.val, q.val) ∈ sameEdgeList) :
    ((B0 p).1 - (B0 q).1) ^ 2 + ((B0 p).2 - (B0 q).2) ^ 2 = 1 := by
  simp only [sameEdgeList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hpq
  rcases hpq with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | hrest
  · exact sq_dist_B0_part1 p q (Or.inl h)
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inl h))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inl h)))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact sq_dist_B0_part1 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))
  · rcases hrest with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | hrest2
    · exact sq_dist_B0_part2 p q (Or.inl h)
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inl h))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inl h)))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    · exact sq_dist_B0_part2 p q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))
    · exact sq_dist_B0_part3 p q hrest2

private lemma sq_dist_B0_of_edge {i j : Fin 32} (h : isSameEdge i j = true) :
    ((B0 i).1 - (B0 j).1) ^ 2 + ((B0 i).2 - (B0 j).2) ^ 2 = 1 := by
  have hsymm : ∀ a b : ℝ × ℝ,
      (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := fun _ _ => by ring
  have hmem : (i.val, j.val) ∈ sameEdgeList ∨ (j.val, i.val) ∈ sameEdgeList := by
    simp only [isSameEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  rcases hmem with h1 | h2
  · exact sq_dist_B0_dir i j h1
  · rw [hsymm]; exact sq_dist_B0_dir j i h2

private lemma sq_dist_cross_of_edge {i j : Fin 32} (h : isCrossEdge i j = true) :
    ((B0 i).1 - ((B0 j).1 + shift.1)) ^ 2 + ((B0 i).2 - ((B0 j).2 + shift.2)) ^ 2 = 1 := by
  simp only [isCrossEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨hi, hj⟩ | ⟨hi, hj⟩) | ⟨hi, hj⟩) | ⟨hi, hj⟩)
  · rw [show i = ⟨28, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj]
    change (v28.1 - (v0.1 + shift.1)) ^ 2 + (v28.2 - (v0.2 + shift.2)) ^ 2 = 1
    rw [show v0.1 + shift.1 = v0Next.1 from (congrArg Prod.fst v0Next_eq).symm,
        show v0.2 + shift.2 = v0Next.2 from (congrArg Prod.snd v0Next_eq).symm]
    exact dV1_dist_tip v26 u6_unit
  · rw [show i = ⟨31, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj]
    change (v31.1 - (v0.1 + shift.1)) ^ 2 + (v31.2 - (v0.2 + shift.2)) ^ 2 = 1
    rw [show v0.1 + shift.1 = v0Next.1 from (congrArg Prod.fst v0Next_eq).symm,
        show v0.2 + shift.2 = v0Next.2 from (congrArg Prod.snd v0Next_eq).symm]
    exact dV2_dist_tip v26 u6_unit
  · rw [show i = ⟨29, by omega⟩ from Fin.ext hi, show j = ⟨4, by omega⟩ from Fin.ext hj]
    change (v29.1 - (v4.1 + shift.1)) ^ 2 + (v29.2 - (v4.2 + shift.2)) ^ 2 = 1
    rw [show v4.1 + shift.1 = v4Next.1 from (congrArg Prod.fst v4Next_eq).symm,
        show v4.2 + shift.2 = v4Next.2 from (congrArg Prod.snd v4Next_eq).symm]
    exact dV1_dist_tip v27 u7_unit
  · rw [show i = ⟨30, by omega⟩ from Fin.ext hi, show j = ⟨4, by omega⟩ from Fin.ext hj]
    change (v30.1 - (v4.1 + shift.1)) ^ 2 + (v30.2 - (v4.2 + shift.2)) ^ 2 = 1
    rw [show v4.1 + shift.1 = v4Next.1 from (congrArg Prod.fst v4Next_eq).symm,
        show v4.2 + shift.2 = v4Next.2 from (congrArg Prod.snd v4Next_eq).symm]
    exact dV2_dist_tip v27 u7_unit

/-! ### 4. Integer-scaled interval arithmetic for all non-unit pairs -/

private structure Box where
  xlo : Int
  xhi : Int
  ylo : Int
  yhi : Int

private def Box.mem (B : Box) (p : ℝ × ℝ) : Prop :=
  (B.xlo : ℝ) / 1000 ≤ p.1 ∧ p.1 ≤ (B.xhi : ℝ) / 1000 ∧
  (B.ylo : ℝ) / 1000 ≤ p.2 ∧ p.2 ≤ (B.yhi : ℝ) / 1000

private def Box.add (A B : Box) : Box :=
  ⟨A.xlo + B.xlo, A.xhi + B.xhi, A.ylo + B.ylo, A.yhi + B.yhi⟩

private lemma Box.mem_add {A B : Box} {p q : ℝ × ℝ} (hp : A.mem p) (hq : B.mem q) :
    (A.add B).mem (p.1 + q.1, p.2 + q.2) := by
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  rcases hq with ⟨gx1, gx2, gy1, gy2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Box.add, Int.cast_add] <;> linarith

private def minAbsSqInt (lo hi : Int) : Int :=
  if 0 < lo then lo * lo else if hi < 0 then hi * hi else 0

private lemma minAbsSqInt_le_sq {lo hi : Int} {x : ℝ}
    (h1 : (lo : ℝ) / 1000 ≤ x) (h2 : x ≤ (hi : ℝ) / 1000) :
    (minAbsSqInt lo hi : ℝ) / 1000000 ≤ x ^ 2 := by
  unfold minAbsSqInt
  split_ifs with hpos hneg
  · have hlo : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hpos
    simp only [Int.cast_mul]; nlinarith
  · have hhi : (hi : ℝ) < 0 := by exact_mod_cast hneg
    simp only [Int.cast_mul]; nlinarith
  · simp only [Int.cast_zero, zero_div]; positivity

private def boxDistSqGeOne (A B : Box) : Bool :=
  1000000 ≤ minAbsSqInt (A.xlo - B.xhi) (A.xhi - B.xlo) +
            minAbsSqInt (A.ylo - B.yhi) (A.yhi - B.ylo)

private lemma one_le_sq_dist_of_box {A B : Box} {p q : ℝ × ℝ}
    (hp : A.mem p) (hq : B.mem q) (h : boxDistSqGeOne A B = true) :
    1 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rcases hp with ⟨ax1, ax2, ay1, ay2⟩
  rcases hq with ⟨bx1, bx2, by1, by2⟩
  have hdx1 : ((A.xlo - B.xhi : Int) : ℝ) / 1000 ≤ p.1 - q.1 := by
    simp only [Int.cast_sub]; linarith
  have hdx2 : p.1 - q.1 ≤ ((A.xhi - B.xlo : Int) : ℝ) / 1000 := by
    simp only [Int.cast_sub]; linarith
  have hdy1 : ((A.ylo - B.yhi : Int) : ℝ) / 1000 ≤ p.2 - q.2 := by
    simp only [Int.cast_sub]; linarith
  have hdy2 : p.2 - q.2 ≤ ((A.yhi - B.ylo : Int) : ℝ) / 1000 := by
    simp only [Int.cast_sub]; linarith
  have hx := minAbsSqInt_le_sq hdx1 hdx2
  have hy := minAbsSqInt_le_sq hdy1 hdy2
  simp only [boxDistSqGeOne, decide_eq_true_eq] at h
  have hreal : (1000000 : ℝ) ≤
      (minAbsSqInt (A.xlo - B.xhi) (A.xhi - B.xlo) : ℝ) +
      (minAbsSqInt (A.ylo - B.yhi) (A.yhi - B.ylo) : ℝ) := by
    exact_mod_cast h
  linarith

private def shiftBox : Box := ⟨6341, 6343, 1298, 1300⟩

private def B0Box (i : Fin 32) : Box :=
  match i.val with
  | 0  => ⟨-867, -866, -2000, -2000⟩
  | 1  => ⟨-867, -866, -1000, -1000⟩
  | 2  => ⟨-867, -866, 0, 0⟩
  | 3  => ⟨-867, -866, 1000, 1000⟩
  | 4  => ⟨-867, -866, 2000, 2000⟩
  | 5  => ⟨0, 0, -1500, -1500⟩
  | 6  => ⟨0, 0, -500, -500⟩
  | 7  => ⟨0, 0, 500, 500⟩
  | 8  => ⟨0, 0, 1500, 1500⟩
  | 9  => ⟨996, 998, -1423, -1422⟩
  | 10 => ⟨607, 608, 2294, 2295⟩
  | 11 => ⟨991, 992, 1371, 1372⟩
  | 12 => ⟨565, 566, -2325, -2324⟩
  | 13 => ⟨1562, 1563, -2248, -2247⟩
  | 14 => ⟨1598, 1599, 2166, 2167⟩
  | 15 => ⟨1983, 1984, 1243, 1244⟩
  | 16 => ⟨2141, 2143, -1433, -1431⟩
  | 17 => ⟨2368, 2369, 320, 321⟩
  | 18 => ⟨2557, 2559, -2342, -2340⟩
  | 19 => ⟨2590, 2591, 2037, 2038⟩
  | 20 => ⟨2752, 2753, -604, -603⟩
  | 21 => ⟨2794, 2795, 3016, 3017⟩
  | 22 => ⟨2975, 2976, 1114, 1115⟩
  | 23 => ⟨3137, 3138, -1527, -1526⟩
  | 24 => ⟨3359, 3360, 191, 192⟩
  | 25 => ⟨3540, 3541, 2350, 2351⟩
  | 26 => ⟨3744, 3745, -732, -731⟩
  | 27 => ⟨3744, 3745, 3329, 3330⟩
  | 28 => ⟨4601, 4602, -217, -216⟩
  | 29 => ⟨4618, 4620, 3814, 3815⟩
  | 30 => ⟨4601, 4602, 2814, 2815⟩
  | _  => ⟨4618, 4620, -1217, -1216⟩

private lemma v13_bounds :
    (15624 : ℝ) / 10000 ≤ v13.1 ∧ v13.1 ≤ (15626 : ℝ) / 10000 ∧
    (-22476 : ℝ) / 10000 ≤ v13.2 ∧ v13.2 ≤ (-22472 : ℝ) / 10000 := by
  have hx := dx5_bounds; have hy := dy5_bounds
  have hD := D5_bounds; have hh := h13_bounds
  have hDpos : 0 < D5 := D5_pos
  have hv23_1 : v23.1 = dx5 := by simp [dx5, v5]
  have hv23_2 : v23.2 = dy5 - 3 / 2 := by simp [dy5, v5]; ring
  have h1 : (-62 : ℝ) / 10000 ≤ h13 * dy5 / D5 ∧ h13 * dy5 / D5 ≤ (-61 : ℝ) / 10000 := by
    constructor
    · rw [le_div_iff₀ hDpos]; nlinarith
    · rw [div_le_iff₀ hDpos]; nlinarith
  have h2 : (7342 : ℝ) / 10000 ≤ h13 * dx5 / D5 ∧ h13 * dx5 / D5 ≤ (7344 : ℝ) / 10000 := by
    constructor
    · rw [le_div_iff₀ hDpos]; nlinarith
    · rw [div_le_iff₀ hDpos]; nlinarith
  simp only [v13, hv23_1, hv23_2, v5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma u3_bounds :
    (9020 : ℝ) / 10000 ≤ u3x ∧ u3x ≤ (9022 : ℝ) / 10000 ∧
    (-4317 : ℝ) / 10000 ≤ u3y ∧ u3y ≤ (-4313 : ℝ) / 10000 := by
  have hv := v13_bounds; have h3 := s3_bounds; have hp := s3_pos
  unfold u3x u3y; simp only [v5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

private lemma u4_bounds :
    (9091 : ℝ) / 10000 ≤ u4x ∧ u4x ≤ (9094 : ℝ) / 10000 ∧
    (4163 : ℝ) / 10000 ≤ u4y ∧ u4y ≤ (4167 : ℝ) / 10000 := by
  have hv := v13_bounds; have hx := dx5_bounds; have hy := dy5_bounds
  have h3 := s3_bounds; have hp := s3_pos
  have hv23_1 : v23.1 = dx5 := by simp [dx5, v5]
  have hv23_2 : v23.2 = dy5 - 3 / 2 := by simp [dy5, v5]; ring
  unfold u4x u4y; rw [hv23_1, hv23_2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

private lemma shift_mem_box : shiftBox.mem shift := by
  have h3 := s3_bounds; have hc6 := c6_bounds; have hs6 := s6_bounds
  simp only [Box.mem, shiftBox, shift, v0Next, dTip, v26, v14, v8, v0, c1, s1, c2, s2]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma B0_mem_box_lo (i : Fin 32) (hi : i.val < 16) : (B0Box i).mem (B0 i) := by
  have h3 := s3_bounds; have hv13 := v13_bounds; have hu3 := u3_bounds
  match i with
  | ⟨0, _⟩  => simp only [Box.mem, B0Box, B0, v0]; norm_num; constructor <;> linarith
  | ⟨1, _⟩  => simp only [Box.mem, B0Box, B0, v1]; norm_num; constructor <;> linarith
  | ⟨2, _⟩  => simp only [Box.mem, B0Box, B0, v2]; norm_num; constructor <;> linarith
  | ⟨3, _⟩  => simp only [Box.mem, B0Box, B0, v3]; norm_num; constructor <;> linarith
  | ⟨4, _⟩  => simp only [Box.mem, B0Box, B0, v4]; norm_num; constructor <;> linarith
  | ⟨5, _⟩  => simp only [Box.mem, B0Box, B0, v5]; norm_num
  | ⟨6, _⟩  => simp only [Box.mem, B0Box, B0, v6]; norm_num
  | ⟨7, _⟩  => simp only [Box.mem, B0Box, B0, v7]; norm_num
  | ⟨8, _⟩  => simp only [Box.mem, B0Box, B0, v8]; norm_num
  | ⟨9, _⟩  => simp only [Box.mem, B0Box, B0, v9, dV1, v5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨10, _⟩ => simp only [Box.mem, B0Box, B0, v10, dV1, v8, c1, s1]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨11, _⟩ => simp only [Box.mem, B0Box, B0, v11, dV2, v8, c1, s1]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨12, _⟩ => simp only [Box.mem, B0Box, B0, v12, dV2, v5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨13, _⟩ => simp only [Box.mem, B0Box, B0]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨14, _⟩ => simp only [Box.mem, B0Box, B0, v14, dTip, v8, c1, s1]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨15, _⟩ => simp only [Box.mem, B0Box, B0, v15, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨n + 16, _⟩ => simp at hi

private lemma B0_mem_box_mid (i : Fin 32) (hlo : 16 ≤ i.val) (hhi : i.val < 24) : (B0Box i).mem (B0 i) := by
  have h3 := s3_bounds; have h94 := s94_bounds; have h3sq := s3_sq
  have hv13 := v13_bounds; have hu4 := u4_bounds
  have hm4x : (173205 : ℝ) / 100000 * (9091 / 10000) / 2 ≤ s3 / 2 * u4x ∧
              s3 / 2 * u4x ≤ (173206 : ℝ) / 100000 * (9094 / 10000) / 2 := by
    constructor <;> nlinarith
  have hm4y : (173205 : ℝ) / 100000 * (4163 / 10000) / 2 ≤ s3 / 2 * u4y ∧
              s3 / 2 * u4y ≤ (173206 : ℝ) / 100000 * (4167 / 10000) / 2 := by
    constructor <;> nlinarith
  match i with
  | ⟨16, _⟩ => simp only [Box.mem, B0Box, B0, v16, dV1]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨17, _⟩ => simp only [Box.mem, B0Box, B0, v17, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨18, _⟩ => simp only [Box.mem, B0Box, B0, v18, dV2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨19, _⟩ => simp only [Box.mem, B0Box, B0, v19, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨20, _⟩ => simp only [Box.mem, B0Box, B0, v20, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨21, _⟩ => simp only [Box.mem, B0Box, B0, v21, dV1, v19, v14, dTip, v8, c1, s1, c2, s2, c5, s5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨22, _⟩ => simp only [Box.mem, B0Box, B0, v22, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨23, _⟩ => simp only [Box.mem, B0Box, B0, v23, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => simp at hlo
  | ⟨n + 24, _⟩ => simp at hhi

private lemma B0_mem_box_top (i : Fin 32) (hlo : 24 ≤ i.val) : (B0Box i).mem (B0 i) := by
  have h3 := s3_bounds; have h94 := s94_bounds; have h3sq := s3_sq
  have hc6 := c6_bounds; have hs6 := s6_bounds
  have hmc6 : (173205 : ℝ) / 100000 * (99984 / 100000) ≤ s3 * c6 ∧
              s3 * c6 ≤ (173206 : ℝ) / 100000 * (99985 / 100000) := by
    constructor <;> nlinarith
  have hms6 : (173205 : ℝ) / 100000 * (1760 / 100000) ≤ s3 * s6 ∧
              s3 * s6 ≤ (173206 : ℝ) / 100000 * (1761 / 100000) := by
    constructor <;> nlinarith
  have hm94 : (173205 : ℝ) / 100000 * (969535 / 100000) ≤ s3 * s94 ∧
              s3 * s94 ≤ (173206 : ℝ) / 100000 * (969536 / 100000) := by
    constructor <;> nlinarith
  match i with
  | ⟨24, _⟩ => simp only [Box.mem, B0Box, B0, v24, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨25, _⟩ => simp only [Box.mem, B0Box, B0, v25, dV2, v19, v14, dTip, v8, c1, s1, c2, s2, c5, s5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨26, _⟩ => simp only [Box.mem, B0Box, B0, v26, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨27, _⟩ => simp only [Box.mem, B0Box, B0, v27, dTip, v19, v14, v8, c1, s1, c2, s2, c5, s5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨28, _⟩ => simp only [Box.mem, B0Box, B0, v28, dV1, v26, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨29, _⟩ => simp only [Box.mem, B0Box, B0, v29, dV1, v27, dTip, v19, v14, v8, c1, s1, c2, s2, c5, s5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨30, _⟩ => simp only [Box.mem, B0Box, B0, v30, dV2, v27, dTip, v19, v14, v8, c1, s1, c2, s2, c5, s5]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  | ⟨31, _⟩ => simp only [Box.mem, B0Box, B0, v31, dV2, v26, v14, dTip, v8, c1, s1, c2, s2]; norm_num; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩
  | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ | ⟨23, _⟩ => simp at hlo
  | ⟨n + 32, h⟩ => omega

private lemma B0_mem_box (i : Fin 32) : (B0Box i).mem (B0 i) := by
  by_cases h1 : i.val < 16
  · exact B0_mem_box_lo i h1
  · by_cases h2 : i.val < 24
    · exact B0_mem_box_mid i (by omega) h2
    · exact B0_mem_box_top i (by omega)

private lemma all_nonunit_same_ok :
    ∀ i j : Fin 32, i ≠ j → isSameEdge i j = false →
      boxDistSqGeOne (B0Box i) (B0Box j) = true := by
  decide

private lemma all_nonunit_cross_ok :
    ∀ i j : Fin 32, isCrossEdge i j = false →
      boxDistSqGeOne (B0Box i) ((B0Box j).add shiftBox) = true := by
  decide

private lemma B0_x_range (i : Fin 32) :
    (-867 : ℝ) / 1000 ≤ (B0 i).1 ∧ (B0 i).1 ≤ (4620 : ℝ) / 1000 := by
  have h := B0_mem_box i
  have hlo : ∀ k : Fin 32, -867 ≤ (B0Box k).xlo := by decide
  have hhi : ∀ k : Fin 32, (B0Box k).xhi ≤ 4620 := by decide
  have h1 : (-867 : ℝ) ≤ ((B0Box i).xlo : ℝ) := by exact_mod_cast hlo i
  have h2 : ((B0Box i).xhi : ℝ) ≤ 4620 := by exact_mod_cast hhi i
  constructor <;> linarith [h.1, h.2.1]

/-- Every two distinct vertices in the periodic chain have distance at least 1. -/
private lemma one_le_dist_chainPt {a b : ℕ} {i j : Fin 32} (hne : (a, i) ≠ (b, j)) :
    1 ≤ dist (chainPt a i) (chainPt b j) := by
  suffices hle : ∀ a b : ℕ, ∀ i j : Fin 32, a ≤ b → (a, i) ≠ (b, j) →
      1 ≤ dist (chainPt a i) (chainPt b j) by
    rcases le_total a b with hab | hba
    · exact hle a b i j hab hne
    · rw [dist_comm]
      exact hle b a j i hba (Ne.symm hne)
  intro a b i j hab hne'
  apply one_le_dist_pt
  rw [dist_shift_inv]
  by_cases h0 : b = a
  · subst h0
    have hij : i ≠ j := fun h => hne' (by simp [h])
    simp only [sub_self, zero_mul, add_zero]
    cases he : isSameEdge i j
    · exact one_le_sq_dist_of_box (B0_mem_box i) (B0_mem_box j) (all_nonunit_same_ok i j hij he)
    · exact le_of_eq (sq_dist_B0_of_edge he).symm
  · by_cases h1 : b = a + 1
    · subst h1
      have hba : ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
      rw [hba, one_mul, one_mul]
      cases he : isCrossEdge i j
      · exact one_le_sq_dist_of_box (B0_mem_box i)
          (Box.mem_add (B0_mem_box j) shift_mem_box) (all_nonunit_cross_ok i j he)
      · exact le_of_eq (sq_dist_cross_of_edge he).symm
    · have h2_nat : 2 ≤ b - a := by omega
      have h2 : (2 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have hcast : (2 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast h2_nat
        rw [Nat.cast_sub hab] at hcast; exact hcast
      have hsh : (6341 : ℝ) / 1000 ≤ shift.1 := shift_mem_box.1
      have hi := B0_x_range i
      have hj := B0_x_range j
      have hdx : (1 : ℝ) ≤ ((B0 j).1 + ((b : ℝ) - (a : ℝ)) * shift.1) - (B0 i).1 := by
        nlinarith
      nlinarith

private lemma chainPt_injective : Function.Injective (fun p : ℕ × Fin 32 => chainPt p.1 p.2) := by
  intro p q hpq
  dsimp only at hpq
  by_contra hne
  have h1 := one_le_dist_chainPt hne
  rw [hpq, dist_self] at h1
  linarith

private lemma dist_chainPt_same_edge (b : ℕ) {i j : Fin 32} (h : isSameEdge i j = true) :
    dist (chainPt b i) (chainPt b j) = 1 := by
  apply dist_pt_eq_one
  rw [dist_shift_inv]
  simp only [sub_self, zero_mul, add_zero]
  exact sq_dist_B0_of_edge h

private lemma dist_chainPt_cross_edge (b : ℕ) {i j : Fin 32} (h : isCrossEdge i j = true) :
    dist (chainPt b i) (chainPt (b + 1) j) = 1 := by
  apply dist_pt_eq_one
  rw [dist_shift_inv]
  have hba : ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 := by push_cast; ring
  rw [hba, one_mul, one_mul]
  exact sq_dist_cross_of_edge h

/-! ### 5. Combinatorial independence bound (telescoping potential) -/

private def ind (b : Bool) : ℕ := if b then 1 else 0

private lemma ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

private lemma ind_add_le_one {a b : Bool} (h : ¬ (a = true ∧ b = true)) :
    ind a + ind b ≤ 1 := by
  cases a <;> cases b <;> simp_all [ind]

private lemma strip_bound (p0 p1 p2 p3 p4 q0 q1 q2 q3 : Bool)
    (e01 : ¬(p0 = true ∧ p1 = true)) (e05 : ¬(p0 = true ∧ q0 = true))
    (e15 : ¬(p1 = true ∧ q0 = true)) (e12 : ¬(p1 = true ∧ p2 = true))
    (e16 : ¬(p1 = true ∧ q1 = true)) (e26 : ¬(p2 = true ∧ q1 = true))
    (e27 : ¬(p2 = true ∧ q2 = true)) (e67 : ¬(q1 = true ∧ q2 = true))
    (e37 : ¬(p3 = true ∧ q2 = true)) (e78 : ¬(q2 = true ∧ q3 = true))
    (e34 : ¬(p3 = true ∧ p4 = true)) (e38 : ¬(p3 = true ∧ q3 = true))
    (e48 : ¬(p4 = true ∧ q3 = true))
    (e23 : ¬(p2 = true ∧ p3 = true)) (e56 : ¬(q0 = true ∧ q1 = true)) :
    ind p0 + ind p1 + ind p2 + ind p3 + ind p4 + ind q0 + ind q1 + ind q2 + ind q3 ≤ 3 ∧
    (p0 = false → p4 = false → (q0 = false ∨ q3 = false) →
      ind p0 + ind p1 + ind p2 + ind p3 + ind p4 + ind q0 + ind q1 + ind q2 + ind q3 ≤ 2) := by
  have h1 := ind_add_le_one e01; have h2 := ind_add_le_one e05; have h3 := ind_add_le_one e15
  have h4 := ind_add_le_one e12; have h5 := ind_add_le_one e16; have h6 := ind_add_le_one e26
  have h7 := ind_add_le_one e27; have h8 := ind_add_le_one e67; have h9 := ind_add_le_one e37
  have h10 := ind_add_le_one e78; have h11 := ind_add_le_one e34; have h12 := ind_add_le_one e38
  have h13 := ind_add_le_one e48; have h14 := ind_add_le_one e23; have h15 := ind_add_le_one e56
  have b0 := ind_le_one p0; have b1 := ind_le_one p1; have b2 := ind_le_one p2
  have b3 := ind_le_one p3; have b4 := ind_le_one p4; have b5 := ind_le_one q0
  have b6 := ind_le_one q1; have b7 := ind_le_one q2; have b8 := ind_le_one q3
  constructor
  · omega
  · intro hp0 hp4 hq
    simp only [hp0, hp4, ind, Bool.false_eq_true, ↓reduceIte] at *
    rcases hq with hq0 | hq3
    · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at *; omega
    · simp only [hq3, Bool.false_eq_true, ↓reduceIte] at *; omega

private lemma sum_fin32_reorder (g : Fin 32 → ℕ) :
    (∑ i : Fin 32, g i) =
      (g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8) +
      (g 14 + g 15 + g 17 + g 20 + g 23 + g 19 + g 22 + g 24 + g 26) +
      (g 10 + g 11) + (g 9 + g 12) + g 13 +
      (g 16 + g 18) + (g 21 + g 25) + g 27 +
      (g 28 + g 31) + (g 29 + g 30) := by
  have huniv : (Finset.univ : Finset (Fin 32)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma block_arith
    (a0 a4 a5 a8 a13 a14 a19 a23 a26 a27 e1 e2 e3 e4 e5 e6 sA sB : ℕ)
    (ha0 : a0 ≤ 1) (ha4 : a4 ≤ 1) (ha5 : a5 ≤ 1) (ha8 : a8 ≤ 1)
    (_ha13 : a13 ≤ 1) (ha14 : a14 ≤ 1) (ha19 : a19 ≤ 1) (ha23 : a23 ≤ 1)
    (ha26 : a26 ≤ 1) (_ha27 : a27 ≤ 1)
    (he1 : e1 ≤ 1) (he1a : e1 + a8 ≤ 1) (he1b : e1 + a14 ≤ 1)
    (he2 : e2 ≤ 1) (he2a : e2 + a5 ≤ 1) (he2b : e2 + a13 ≤ 1)
    (he3 : e3 ≤ 1) (he3a : e3 + a13 ≤ 1) (he3b : e3 + a23 ≤ 1)
    (he4 : e4 ≤ 1) (he4a : e4 + a19 ≤ 1) (he4b : e4 + a27 ≤ 1)
    (he5 : e5 ≤ 1) (he5a : e5 + a26 ≤ 1)
    (he6 : e6 ≤ 1) (he6a : e6 + a27 ≤ 1)
    (_h05 : a0 + a5 ≤ 1) (_h48 : a4 + a8 ≤ 1) (_h1419 : a14 + a19 ≤ 1) (_h2326 : a23 + a26 ≤ 1)
    (hsA3 : sA ≤ 3) (hsB3 : sB ≤ 3)
    (hsA2 : a0 = 0 → a4 = 0 → (a5 = 0 ∨ a8 = 0) → sA ≤ 2)
    (hsB2 : a14 = 0 → a23 = 0 → (a19 = 0 ∨ a26 = 0) → sB ≤ 2) :
    (sA + sB + e1 + e2 + a13 + e3 + e4 + a27 + e5 + e6) +
      (if a0 = 0 ∧ a4 = 0 then 1 else 0) ≤
      10 + (if e5 = 1 ∧ e6 = 1 then 1 else 0) := by
  by_cases hA_cond : a0 = 0 ∧ a4 = 0 ∧ (a5 = 0 ∨ a8 = 0)
  · have hA := hsA2 hA_cond.1 hA_cond.2.1 hA_cond.2.2
    by_cases hB_cond : a14 = 0 ∧ a23 = 0 ∧ (a19 = 0 ∨ a26 = 0)
    · have hB := hsB2 hB_cond.1 hB_cond.2.1 hB_cond.2.2; split_ifs <;> omega
    · split_ifs <;> omega
  · by_cases hB_cond : a14 = 0 ∧ a23 = 0 ∧ (a19 = 0 ∨ a26 = 0)
    · have hB := hsB2 hB_cond.1 hB_cond.2.1 hB_cond.2.2; split_ifs <;> omega
    · split_ifs <;> omega

private lemma block_potential_bound (f : Fin 32 → Bool)
    (hind : ∀ i j : Fin 32, isSameEdge i j = true → ¬ (f i = true ∧ f j = true)) :
    (∑ i : Fin 32, ind (f i)) + (if f 0 = false ∧ f 4 = false then 1 else 0) ≤
      10 + (if (f 28 = true ∨ f 31 = true) ∧ (f 29 = true ∨ f 30 = true) then 1 else 0) := by
  have he : ∀ a b : Fin 32, isSameEdge a b = true → ¬ (f a = true ∧ f b = true) := hind
  have hA := strip_bound (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
    (he 0 1 (by decide)) (he 0 5 (by decide)) (he 1 5 (by decide)) (he 1 2 (by decide))
    (he 1 6 (by decide)) (he 2 6 (by decide)) (he 2 7 (by decide)) (he 6 7 (by decide))
    (he 3 7 (by decide)) (he 7 8 (by decide)) (he 3 4 (by decide)) (he 3 8 (by decide))
    (he 4 8 (by decide)) (he 2 3 (by decide)) (he 5 6 (by decide))
  have hB := strip_bound (f 14) (f 15) (f 17) (f 20) (f 23) (f 19) (f 22) (f 24) (f 26)
    (he 14 15 (by decide)) (he 14 19 (by decide)) (he 15 19 (by decide)) (he 15 17 (by decide))
    (he 15 22 (by decide)) (he 17 22 (by decide)) (he 17 24 (by decide)) (he 22 24 (by decide))
    (he 20 24 (by decide)) (he 24 26 (by decide)) (he 20 23 (by decide)) (he 20 26 (by decide))
    (he 23 26 (by decide)) (he 17 20 (by decide)) (he 19 22 (by decide))
  have h10_11 := ind_add_le_one (he 10 11 (by decide))
  have h8_10  := ind_add_le_one (he 8 10 (by decide))
  have h8_11  := ind_add_le_one (he 8 11 (by decide))
  have h10_14 := ind_add_le_one (he 10 14 (by decide))
  have h11_14 := ind_add_le_one (he 11 14 (by decide))
  have h9_12  := ind_add_le_one (he 9 12 (by decide))
  have h5_9   := ind_add_le_one (he 5 9 (by decide))
  have h5_12  := ind_add_le_one (he 5 12 (by decide))
  have h9_13  := ind_add_le_one (he 9 13 (by decide))
  have h12_13 := ind_add_le_one (he 12 13 (by decide))
  have h16_18 := ind_add_le_one (he 16 18 (by decide))
  have h13_16 := ind_add_le_one (he 13 16 (by decide))
  have h13_18 := ind_add_le_one (he 13 18 (by decide))
  have h16_23 := ind_add_le_one (he 16 23 (by decide))
  have h18_23 := ind_add_le_one (he 18 23 (by decide))
  have h21_25 := ind_add_le_one (he 21 25 (by decide))
  have h19_21 := ind_add_le_one (he 19 21 (by decide))
  have h19_25 := ind_add_le_one (he 19 25 (by decide))
  have h21_27 := ind_add_le_one (he 21 27 (by decide))
  have h25_27 := ind_add_le_one (he 25 27 (by decide))
  have h28_31 := ind_add_le_one (he 28 31 (by decide))
  have h26_28 := ind_add_le_one (he 26 28 (by decide))
  have h26_31 := ind_add_le_one (he 26 31 (by decide))
  have h29_30 := ind_add_le_one (he 29 30 (by decide))
  have h27_29 := ind_add_le_one (he 27 29 (by decide))
  have h27_30 := ind_add_le_one (he 27 30 (by decide))
  have h0_5   := ind_add_le_one (he 0 5 (by decide))
  have h4_8   := ind_add_le_one (he 4 8 (by decide))
  have h14_19 := ind_add_le_one (he 14 19 (by decide))
  have h23_26 := ind_add_le_one (he 23 26 (by decide))
  rw [sum_fin32_reorder (fun i => ind (f i))]
  have hpin_eq : (if f 0 = false ∧ f 4 = false then 1 else 0) =
      (if ind (f 0) = 0 ∧ ind (f 4) = 0 then 1 else 0) := by
    cases f 0 <;> cases f 4 <;> simp [ind]
  have hpout_eq : (if (f 28 = true ∨ f 31 = true) ∧ (f 29 = true ∨ f 30 = true) then 1 else 0) =
      (if ind (f 28) + ind (f 31) = 1 ∧ ind (f 29) + ind (f 30) = 1 then 1 else 0) := by
    have h28_31' : ¬ (f 28 = true ∧ f 31 = true) := he 28 31 (by decide)
    have h29_30' : ¬ (f 29 = true ∧ f 30 = true) := he 29 30 (by decide)
    generalize f 28 = b28, f 31 = b31, f 29 = b29, f 30 = b30 at h28_31' h29_30' ⊢
    cases b28 <;> cases b31 <;> cases b29 <;> cases b30 <;> simp [ind] at h28_31' h29_30' ⊢
  rw [hpin_eq, hpout_eq]
  refine block_arith
    (ind (f 0)) (ind (f 4)) (ind (f 5)) (ind (f 8)) (ind (f 13))
    (ind (f 14)) (ind (f 19)) (ind (f 23)) (ind (f 26)) (ind (f 27))
    (ind (f 10) + ind (f 11)) (ind (f 9) + ind (f 12)) (ind (f 16) + ind (f 18))
    (ind (f 21) + ind (f 25)) (ind (f 28) + ind (f 31)) (ind (f 29) + ind (f 30))
    (ind (f 0) + ind (f 1) + ind (f 2) + ind (f 3) + ind (f 4) +
     ind (f 5) + ind (f 6) + ind (f 7) + ind (f 8))
    (ind (f 14) + ind (f 15) + ind (f 17) + ind (f 20) + ind (f 23) +
     ind (f 19) + ind (f 22) + ind (f 24) + ind (f 26))
    (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
    (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
    h10_11 (by omega) (by omega) h9_12 (by omega) (by omega)
    h16_18 (by omega) (by omega) h21_25 (by omega) (by omega)
    h28_31 (by omega) h29_30 (by omega)
    h0_5 h4_8 h14_19 h23_26 hA.1 hB.1 ?_ ?_
  · intro h0 h4 h58
    have hf0 : f 0 = false := by cases hf : f 0 <;> simp_all [ind]
    have hf4 : f 4 = false := by cases hf : f 4 <;> simp_all [ind]
    have hf58 : f 5 = false ∨ f 8 = false := by
      rcases h58 with h5 | h8
      · left; cases hf : f 5 <;> simp_all [ind]
      · right; cases hf : f 8 <;> simp_all [ind]
    exact hA.2 hf0 hf4 hf58
  · intro h14 h23 h1926
    have hf14 : f 14 = false := by cases hf : f 14 <;> simp_all [ind]
    have hf23 : f 23 = false := by cases hf : f 23 <;> simp_all [ind]
    have hf1926 : f 19 = false ∨ f 26 = false := by
      rcases h1926 with h19 | h26
      · left; cases hf : f 19 <;> simp_all [ind]
      · right; cases hf : f 26 <;> simp_all [ind]
    exact hB.2 hf14 hf23 hf1926

/-! ### 6. Chain point set `X_k` and independence number bound -/

noncomputable def chainFinset (k : ℕ) : Finset Pt :=
  (Finset.univ : Finset (Fin k × Fin 32)).image (fun p => chainPt p.1.val p.2)

private lemma chainFinset_card (k : ℕ) : (chainFinset k).card = 32 * k := by
  unfold chainFinset
  rw [Finset.card_image_of_injective]
  · simp [mul_comm]
  · intro p q hpq
    have h := chainPt_injective (a₁ := (p.1.val, p.2)) (a₂ := (q.1.val, q.2)) hpq
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) h2

private lemma chainFinset_pairwise (k : ℕ) :
    (chainFinset k : Set Pt).Pairwise (fun x y => 1 ≤ dist x y) := by
  intro x hx y hy hxy
  simp only [chainFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
    true_and] at hx hy
  rcases hx with ⟨⟨a, i⟩, rfl⟩
  rcases hy with ⟨⟨b, j⟩, rfl⟩
  apply one_le_dist_chainPt
  intro heq
  apply hxy
  rw [show a.val = b.val from congrArg Prod.fst heq, show i = j from congrArg Prod.snd heq]

private lemma chainFinset_indepNum_le (k : ℕ) :
    (UnitDistancePlaneGraph (chainFinset k : Set Pt)).indepNum ≤ 10 * k + 1 := by
  classical
  rw [SimpleGraph.indepNum]
  refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
  rintro m ⟨S, hS⟩
  rw [SimpleGraph.isNIndepSet_iff] at hS
  rcases hS with ⟨hSind, hScard⟩
  rw [← hScard]
  let memPt (b : Fin k) (i : Fin 32) : (chainFinset k : Set Pt) :=
    ⟨chainPt b.val i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩
  let f : Fin k → Fin 32 → Bool := fun b i => decide (memPt b i ∈ S)
  have hcard_eq : S.card = ∑ b : Fin k, ∑ i : Fin 32, ind (f b i) := by
    have hinj : Function.Injective (fun p : Fin k × Fin 32 => memPt p.1 p.2) := by
      intro p q hpq
      have hval : chainPt p.1.val p.2 = chainPt q.1.val q.2 := congrArg Subtype.val hpq
      have h := chainPt_injective (a₁ := (p.1.val, p.2)) (a₂ := (q.1.val, q.2)) hval
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) h2
    let T : Finset (Fin k × Fin 32) := Finset.univ.filter (fun p => memPt p.1 p.2 ∈ S)
    have hImg : T.image (fun p => memPt p.1 p.2) = S := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hx
        have hx' : x.1 ∈ chainFinset k := Finset.mem_coe.mp x.2
        rcases Finset.mem_image.mp hx' with ⟨p, _, hp⟩
        exact ⟨p, by rwa [show memPt p.1 p.2 = x from Subtype.ext hp], Subtype.ext hp⟩
    have h1 : S.card = T.card := by
      rw [← hImg, Finset.card_image_of_injective _ hinj]
    rw [h1]
    change (Finset.univ.filter (fun p : Fin k × Fin 32 => memPt p.1 p.2 ∈ S)).card = _
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : memPt b i ∈ S
    · simp only [h, ↓reduceIte, f, decide_eq_true_eq, ind]
    · simp only [h, ↓reduceIte, f, decide_false, ind, Bool.false_eq_true]
  rw [hcard_eq]
  have hind_same : ∀ b : Fin k, ∀ i j : Fin 32, isSameEdge i j = true →
      ¬ (f b i = true ∧ f b j = true) := by
    intro b i j he ⟨hi, hj⟩
    have hi' : memPt b i ∈ S := of_decide_eq_true hi
    have hj' : memPt b j ∈ S := of_decide_eq_true hj
    have hne : memPt b i ≠ memPt b j := by
      intro heq
      have hd := dist_chainPt_same_edge b.val he
      have hval : chainPt b.val i = chainPt b.val j := congrArg Subtype.val heq
      rw [hval, dist_self] at hd
      norm_num at hd
    exact hSind hi' hj' hne (dist_chainPt_same_edge b.val he)
  let phiOut (b : Fin k) : ℕ :=
    if (f b 28 = true ∨ f b 31 = true) ∧ (f b 29 = true ∨ f b 30 = true) then 1 else 0
  let phiIn (b : Fin k) : ℕ :=
    if f b 0 = false ∧ f b 4 = false then 1 else 0
  have hcross : ∀ (b : ℕ) (hb : b + 1 < k),
      phiOut ⟨b, by omega⟩ ≤ phiIn ⟨b + 1, hb⟩ := by
    intro b hb
    by_cases hp : (f ⟨b, by omega⟩ 28 = true ∨ f ⟨b, by omega⟩ 31 = true) ∧
                  (f ⟨b, by omega⟩ 29 = true ∨ f ⟨b, by omega⟩ 30 = true)
    · have hnot0 : f ⟨b + 1, hb⟩ 0 = false := by
        by_contra h0
        have h0t : f ⟨b + 1, hb⟩ 0 = true := by cases hf : f ⟨b + 1, hb⟩ 0 <;> simp_all
        rcases hp.1 with h28 | h31
        · have hd := dist_chainPt_cross_edge b (i := 28) (j := 0) (by decide)
          have hne : memPt ⟨b, by omega⟩ 28 ≠ memPt ⟨b + 1, hb⟩ 0 := by
            intro heq
            have hval : chainPt b 28 = chainPt (b + 1) 0 := congrArg Subtype.val heq
            rw [hval, dist_self] at hd; norm_num at hd
          exact hSind (of_decide_eq_true h28) (of_decide_eq_true h0t) hne hd
        · have hd := dist_chainPt_cross_edge b (i := 31) (j := 0) (by decide)
          have hne : memPt ⟨b, by omega⟩ 31 ≠ memPt ⟨b + 1, hb⟩ 0 := by
            intro heq
            have hval : chainPt b 31 = chainPt (b + 1) 0 := congrArg Subtype.val heq
            rw [hval, dist_self] at hd; norm_num at hd
          exact hSind (of_decide_eq_true h31) (of_decide_eq_true h0t) hne hd
      have hnot4 : f ⟨b + 1, hb⟩ 4 = false := by
        by_contra h4
        have h4t : f ⟨b + 1, hb⟩ 4 = true := by cases hf : f ⟨b + 1, hb⟩ 4 <;> simp_all
        rcases hp.2 with h29 | h30
        · have hd := dist_chainPt_cross_edge b (i := 29) (j := 4) (by decide)
          have hne : memPt ⟨b, by omega⟩ 29 ≠ memPt ⟨b + 1, hb⟩ 4 := by
            intro heq
            have hval : chainPt b 29 = chainPt (b + 1) 4 := congrArg Subtype.val heq
            rw [hval, dist_self] at hd; norm_num at hd
          exact hSind (of_decide_eq_true h29) (of_decide_eq_true h4t) hne hd
        · have hd := dist_chainPt_cross_edge b (i := 30) (j := 4) (by decide)
          have hne : memPt ⟨b, by omega⟩ 30 ≠ memPt ⟨b + 1, hb⟩ 4 := by
            intro heq
            have hval : chainPt b 30 = chainPt (b + 1) 4 := congrArg Subtype.val heq
            rw [hval, dist_self] at hd; norm_num at hd
          exact hSind (of_decide_eq_true h30) (of_decide_eq_true h4t) hne hd
      simp [phiOut, phiIn, hp, hnot0, hnot4]
    · simp [phiOut, hp]
  have htel : ∀ m : ℕ, (hm : m ≤ k) →
      (∑ b ∈ Finset.univ.filter (fun x : Fin k => x.val < m), ∑ i : Fin 32, ind (f b i)) ≤
        10 * m + (if h : 0 < m then phiOut ⟨m - 1, by omega⟩ else 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hsplit :
          (Finset.univ.filter (fun x : Fin k => x.val < m + 1)) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun x : Fin k => x.val < m)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun x : Fin k => x.val < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hblk := block_potential_bound (f ⟨m, hm⟩) (hind_same ⟨m, hm⟩)
      have hprev := ih (by omega)
      cases m with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceDIte, mul_zero, add_zero, Nat.zero_lt_succ,
          Nat.add_sub_cancel] at hprev ⊢
        simp only [phiOut] at ⊢
        omega
      | succ m' =>
        have hcr := hcross m' hm
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hprev ⊢
        simp only [phiOut, phiIn] at hprev hcr ⊢
        omega
  have hfull := htel k le_rfl
  have huniv : Finset.univ.filter (fun x : Fin k => x.val < k) = Finset.univ := by
    ext x; simp
  rw [huniv] at hfull
  have hphi_le : (if h : 0 < k then phiOut ⟨k - 1, by omega⟩ else 0) ≤ 1 := by
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceDIte, phiOut]; split_ifs <;> omega
    · simp [hk]
  omega

private lemma g_chain_le (k : ℕ) : Erdos1066.g (32 * k) ≤ 10 * k + 1 := by
  have hgle : Erdos1066.g (chainFinset k).card ≤
      (UnitDistancePlaneGraph (chainFinset k : Set Pt)).indepNum := by
    refine csSup_le ⟨0, fun _ _ _ => Nat.zero_le _⟩ ?_
    intro m hm
    exact hm (chainFinset k) rfl (chainFinset_pairwise k)
  rw [chainFinset_card] at hgle
  exact hgle.trans (chainFinset_indepNum_le k)

end Erdos1066.PachTothProof

namespace Erdos1066

open Filter

/--
Pach and Tóth (1996) proved the upper bound $g(n) \leq \frac{5}{16}n$ (stated here as
$g(n) \leq (\frac{5}{16} + \varepsilon)n$ for infinitely many $n$, for every $\varepsilon > 0$).
-/
public theorem erdos_1066.variants.pach_toth :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n := by
  intro ε hε
  rw [Filter.frequently_atTop]
  intro N
  let k : ℕ := max N (Nat.ceil (1 / (32 * ε)) + 1)
  refine ⟨32 * k, by omega, ?_⟩
  have hg : (g (32 * k) : ℝ) ≤ (10 * k + 1 : ℝ) := by
    exact_mod_cast PachTothProof.g_chain_le k
  have hk_ge : 1 / (32 * ε) ≤ (k : ℝ) := by
    have h1 : Nat.ceil (1 / (32 * ε)) ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h32ε : (0 : ℝ) < 32 * ε := by positivity
  have h1_le : (1 : ℝ) ≤ 32 * ε * (k : ℝ) := by
    have := (div_le_iff₀ h32ε).mp hk_ge
    linarith
  have hcast : ((32 * k : ℕ) : ℝ) = 32 * (k : ℝ) := by push_cast; ring
  rw [hcast]
  linarith

end Erdos1066
