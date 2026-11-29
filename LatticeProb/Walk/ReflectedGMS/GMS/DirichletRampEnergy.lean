import LatticeProb.Network.Basic

/-!
# The energy of the ramp competitor in the Dirichlet argument

Let `ρ` be a function on the vertices of a network whose increments along every edge `{x, y}` are
at most `d x + d y`, and let `a > 0`. The ramp `φ = max(0, min(1, 2ρ/a - 1))` vanishes where
`ρ ≤ a/2`, equals one where `ρ ≥ a`, and has Lipschitz constant `2/a` in `ρ`. Its energy over any
index set `S` is at most `16/a²` times the sum of `d(x)² π(x)` over the vertices `x` of any set `T`
containing both endpoints of every edge from `S` with `ρ < a` at one of its endpoints; here
`π(x)` is the total conductance at `x`.

This is the competitor of the Dirichlet bound (2) in the written proof of the uniform-start step of
GMS Theorem 3.10 (arXiv:1807.07515; "Uniform starting points for the GMS invariance principle",
section "From area fraction to all graph starts"): "The Dirichlet principle and the competitor
`max(0, min(1, 2ρ(p(H))/a - 1))` give (2). Indeed `|p(H) - p(H')| ≤ d_H + d_{H'}` on an edge
because adjacent cells intersect. The competitor has Lipschitz constant `2/a`, and its varying
edges have both cells meeting `Q_{2a}` for large `k`. Apply (1)."

## Main results

* `dirichletRamp_eq_zero`, `dirichletRamp_eq_one`, `dirichletRamp_nonneg`,
  `dirichletRamp_le_one`: the boundary values and bounds of the ramp.
* `abs_dirichletRamp_sub_le`: the Lipschitz bound.
* `energyOn_dirichletRamp_le`: the energy bound.
-/

set_option autoImplicit false

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network

/-- The ramp `max(0, min(1, 2t/a - 1))`: zero for `t ≤ a/2` and one for `t ≥ a`. -/
noncomputable def dirichletRamp (a t : ℝ) : ℝ := max 0 (min 1 (2 * t / a - 1))

theorem dirichletRamp_nonneg (a t : ℝ) : 0 ≤ dirichletRamp a t := le_max_left _ _

theorem dirichletRamp_le_one (a t : ℝ) : dirichletRamp a t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem dirichletRamp_eq_zero {a t : ℝ} (ha : 0 < a) (ht : t ≤ a / 2) :
    dirichletRamp a t = 0 := by
  have h : 2 * t / a ≤ 1 := by
    rw [div_le_one ha]
    linarith
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem dirichletRamp_eq_one {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : dirichletRamp a t = 1 := by
  have h2 : 2 ≤ 2 * t / a := by
    rw [le_div_iff₀ ha]
    linarith
  have h : 1 ≤ 2 * t / a - 1 := by linarith
  rw [dirichletRamp, min_eq_left h, max_eq_right zero_le_one]

/-- The ramp has Lipschitz constant `2/a`. -/
theorem abs_dirichletRamp_sub_le {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    |dirichletRamp a s - dirichletRamp a t| ≤ 2 / a * |s - t| := by
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 * s / a - 1)) 0 (min 1 (2 * t / a - 1))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 * s / a - 1) 1 (2 * t / a - 1)
  simp only [sub_self, abs_zero] at h1 h2
  calc |dirichletRamp a s - dirichletRamp a t|
      ≤ |min 1 (2 * s / a - 1) - min 1 (2 * t / a - 1)| :=
        h1.trans (max_le (abs_nonneg _) le_rfl)
    _ ≤ |2 * s / a - 1 - (2 * t / a - 1)| := h2.trans (max_le (abs_nonneg _) le_rfl)
    _ = 2 / a * |s - t| := by
      rw [show 2 * s / a - 1 - (2 * t / a - 1) = 2 / a * (s - t) by ring, abs_mul,
        abs_of_pos (div_pos two_pos ha)]

section Energy

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ}

/-- The total conductance from `x` into any finite set is at most the total conductance `π(x)`. -/
theorem sum_cond_le_weight (hc : IsCond G c) (x : V) (T : Finset V) :
    ∑ y ∈ T, c x y ≤ weight G c x := by
  classical
  calc ∑ y ∈ T, c x y = ∑ y ∈ T.filter (G.Adj x), c x y :=
        (Finset.sum_filter_of_ne fun y _ h => not_not.1 fun hxy => h (hc.zero_of_not_adj hxy)).symm
    _ ≤ ∑ y ∈ G.neighborFinset x, c x y :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy => (G.mem_neighborFinset x y).2 (Finset.mem_filter.1 hy).2)
          (fun y _ _ => hc.nonneg x y)

omit [G.LocallyFinite] in
/-- The edge term of the ramp along an edge is at most `8/a² c(x,y) (d(x)² + d(y)²)`. -/
theorem cond_mul_dirichletRamp_sub_sq_le (hc : IsCond G c) {a : ℝ} (ha : 0 < a)
    (ρ d : V → ℝ) (hρ : ∀ x y, G.Adj x y → |ρ x - ρ y| ≤ d x + d y) {x y : V}
    (hxy : G.Adj x y) :
    c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2 ≤
      8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) := by
  have h1 : |dirichletRamp a (ρ x) - dirichletRamp a (ρ y)| ≤ 2 / a * (d x + d y) :=
    (abs_dirichletRamp_sub_le ha _ _).trans
      (mul_le_mul_of_nonneg_left (hρ x y hxy) (div_pos two_pos ha).le)
  have h2 : (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2 ≤ (2 / a * (d x + d y)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (2 / a * (d x + d y)) ^ 2 ≤ 8 / a ^ 2 * (d x ^ 2 + d y ^ 2) := by
    have he : 8 / a ^ 2 * (d x ^ 2 + d y ^ 2) - (2 / a * (d x + d y)) ^ 2 =
        4 / a ^ 2 * (d x - d y) ^ 2 := by
      ring
    have hn : 0 ≤ 4 / a ^ 2 * (d x - d y) ^ 2 := by positivity
    linarith
  calc c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2
      ≤ c x y * (8 / a ^ 2 * (d x ^ 2 + d y ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (hc.nonneg x y)
    _ = 8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) := by ring

/-- **The energy of the ramp competitor.** If the increments of `ρ` along every edge `{x, y}` are
at most `d x + d y`, then for `a > 0` the energy over `S` of the ramp `max(0, min(1, 2ρ/a - 1))`
is at most `16/a² Σ_{x ∈ T} d(x)² π(x)`, for every `T` containing both endpoints of each edge from
`S` with `ρ < a` at one of its endpoints. -/
theorem energyOn_dirichletRamp_le (hc : IsCond G c) (S : Finset V) {a : ℝ} (ha : 0 < a)
    (ρ d : V → ℝ) (hρ : ∀ x y, G.Adj x y → |ρ x - ρ y| ≤ d x + d y) (T : Finset V)
    (hT : ∀ x ∈ S, ∀ y, G.Adj x y → (ρ x < a ∨ ρ y < a) → x ∈ T ∧ y ∈ T) :
    energyOn G c S (fun x => dirichletRamp a (ρ x)) ≤
      16 / a ^ 2 * ∑ x ∈ T, d x ^ 2 * weight G c x := by
  classical
  have hK : ∀ x y, 0 ≤ 8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) := fun x y => by
    have := hc.nonneg x y
    positivity
  have ht0 : ∀ x ∈ S, ∀ y ∈ G.neighborFinset x,
      c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2 ≠ 0 → x ∈ T ∧ y ∈ T := by
    intro x hx y hy hne
    refine hT x hx y ((G.mem_neighborFinset x y).1 hy) ?_
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hne (by rw [dirichletRamp_eq_one ha h.1, dirichletRamp_eq_one ha h.2]; simp)
  have hsym : ∑ x ∈ T, ∑ y ∈ T, c x y * d y ^ 2 = ∑ x ∈ T, ∑ y ∈ T, c x y * d x ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hc.symm y x]
  have e1 : ∑ x ∈ T, ∑ y ∈ T, 8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) =
      8 / a ^ 2 * (∑ x ∈ T, ∑ y ∈ T, c x y * d x ^ 2) +
        8 / a ^ 2 * (∑ x ∈ T, ∑ y ∈ T, c x y * d y ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x ∈ T, ∑ y ∈ T, c x y * d x ^ 2 = ∑ x ∈ T, d x ^ 2 * ∑ y ∈ T, c x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have e3 : ∑ x ∈ T, d x ^ 2 * ∑ y ∈ T, c x y ≤ ∑ x ∈ T, d x ^ 2 * weight G c x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_cond_le_weight hc x T)
      (sq_nonneg _)
  rw [energyOn_eq_sum]
  calc ∑ x ∈ S, ∑ y ∈ G.neighborFinset x,
        c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2
      = ∑ x ∈ S.filter (· ∈ T), ∑ y ∈ G.neighborFinset x,
          c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2 := by
        refine (Finset.sum_filter_of_ne fun x hx hne => ?_).symm
        obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact (ht0 x hx y hy hy0).1
    _ = ∑ x ∈ S.filter (· ∈ T), ∑ y ∈ (G.neighborFinset x).filter (· ∈ T),
          c x y * (dirichletRamp a (ρ x) - dirichletRamp a (ρ y)) ^ 2 :=
        Finset.sum_congr rfl fun x hx => (Finset.sum_filter_of_ne fun y hy hne =>
          (ht0 x (Finset.mem_filter.1 hx).1 y hy hne).2).symm
    _ ≤ ∑ x ∈ S.filter (· ∈ T), ∑ y ∈ (G.neighborFinset x).filter (· ∈ T),
          8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy =>
          cond_mul_dirichletRamp_sub_sq_le hc ha ρ d hρ
            ((G.mem_neighborFinset x y).1 (Finset.mem_filter.1 hy).1)
    _ ≤ ∑ x ∈ S.filter (· ∈ T), ∑ y ∈ T, 8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
          (fun y hy => (Finset.mem_filter.1 hy).2) (fun y _ _ => hK x y)
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, 8 / a ^ 2 * (c x y * (d x ^ 2 + d y ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
          (fun x _ _ => Finset.sum_nonneg fun y _ => hK x y)
    _ = 16 / a ^ 2 * ∑ x ∈ T, ∑ y ∈ T, c x y * d x ^ 2 := by
        rw [e1, hsym]
        ring
    _ ≤ 16 / a ^ 2 * ∑ x ∈ T, d x ^ 2 * weight G c x := by
        rw [e2]
        exact mul_le_mul_of_nonneg_left e3 (by positivity)

end Energy

end ReflectedGMS.GMS
