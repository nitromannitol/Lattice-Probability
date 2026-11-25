import LatticeProb.Bonanno.ReflectedGMS.GMS.CellNetworkHitBound

/-!
# Capping a superharmonic function inside a perimeter

Let `u ≥ 0` be superharmonic for a network off a set `I`, and let `R` be a set of vertices whose
neighbours all lie in `R` or on a perimeter `P` where `u ≤ κ`. Capping `u` at `κ` on `R`,

`cappedOn R u κ y = min (u y) κ` for `y ∈ R` and `u y` otherwise,

gives again a function which is superharmonic off `I`. For the simple random walk on the cells
of a cell configuration this bounds by `κ` the probability, from any cell of `R ∪ P`, of visiting
`I` first in `W`, provided `R` meets no cell of `I ∩ W` and `u ≥ 1` on `I ∩ W`.

This is the last step of the perimeter argument for uniform starting points in the GMS invariance
principle ("Uniform starting points for the GMS invariance principle", section "From area fraction
to all graph starts", the written proof of the uniform-start step of GMS Theorem 3.10,
arXiv:1807.07515): `u ≤ C/√J` on all perimeter cells, every graph path from the start to `A_1`
meets a perimeter cell, and stopping there or at `A_0` gives `u(H_z) ≤ C/√J`.

## Main results

* `netLaplacian_cappedOn_nonpos`: capping inside a perimeter preserves superharmonicity.
* `CellConfig.chainLaw_hitEvent_le_of_perimeter`: the hitting bound on the cell network.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity

section Network

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ}

/-- The network Laplacian at `x` is monotone in the values at the neighbours of `x`. -/
theorem netLaplacian_le_of_le (hc : IsCond G c) {f g : V → ℝ} {x : V}
    (hle : ∀ y, G.Adj x y → g y ≤ f y) (hx : g x = f x) :
    netLaplacian G c g x ≤ netLaplacian G c f x := by
  unfold netLaplacian
  refine Finset.sum_le_sum fun y hy => ?_
  have hadj : G.Adj x y := (G.mem_neighborFinset x y).1 hy
  have h1 := hle y hadj
  refine mul_le_mul_of_nonneg_left ?_ (hc.nonneg x y)
  rw [hx]
  linarith

/-- A function which is at most its value at `x` at every neighbour of `x` has nonpositive network
Laplacian at `x`. -/
theorem netLaplacian_nonpos_of_le_self (hc : IsCond G c) {g : V → ℝ} {x : V}
    (hle : ∀ y, G.Adj x y → g y ≤ g x) : netLaplacian G c g x ≤ 0 := by
  unfold netLaplacian
  refine Finset.sum_nonpos fun y hy => ?_
  have hadj : G.Adj x y := (G.mem_neighborFinset x y).1 hy
  have h1 := hle y hadj
  exact mul_nonpos_of_nonneg_of_nonpos (hc.nonneg x y) (by linarith)

open Classical in
/-- `u` capped at `κ` on the set `R`. -/
noncomputable def cappedOn (R : Set V) (u : V → ℝ) (κ : ℝ) (y : V) : ℝ :=
  if y ∈ R then min (u y) κ else u y

theorem cappedOn_of_mem {R : Set V} {u : V → ℝ} {κ : ℝ} {y : V} (hy : y ∈ R) :
    cappedOn R u κ y = min (u y) κ := by
  rw [cappedOn, ite_eq_left hy]

theorem cappedOn_of_notMem {R : Set V} {u : V → ℝ} {κ : ℝ} {y : V} (hy : y ∉ R) :
    cappedOn R u κ y = u y := by
  rw [cappedOn, ite_eq_right hy]

theorem cappedOn_le (R : Set V) (u : V → ℝ) (κ : ℝ) (y : V) : cappedOn R u κ y ≤ u y := by
  by_cases hy : y ∈ R
  · rw [cappedOn_of_mem hy]
    exact min_le_left _ _
  · exact (cappedOn_of_notMem hy).le

theorem cappedOn_nonneg {R : Set V} {u : V → ℝ} {κ : ℝ} (hu : ∀ y, 0 ≤ u y) (hκ : 0 ≤ κ)
    (y : V) : 0 ≤ cappedOn R u κ y := by
  by_cases hy : y ∈ R
  · rw [cappedOn_of_mem hy]
    exact le_min (hu y) hκ
  · rw [cappedOn_of_notMem hy]
    exact hu y

/-- On `R ∪ P`, where `u ≤ κ` on `P`, the capped function is at most `κ`. -/
theorem cappedOn_le_of_mem_union {R P : Set V} {u : V → ℝ} {κ : ℝ} (hP : ∀ y ∈ P, u y ≤ κ)
    {y : V} (hy : y ∈ R ∪ P) : cappedOn R u κ y ≤ κ := by
  by_cases hyR : y ∈ R
  · rw [cappedOn_of_mem hyR]
    exact min_le_right _ _
  · rw [cappedOn_of_notMem hyR]
    exact hP y (Or.resolve_left hy hyR)

/-- **Capping inside a perimeter preserves superharmonicity.** If every neighbour of a vertex of
`R` lies in `R` or in `P`, and `u ≤ κ` on `P`, then at every vertex where `u` has nonpositive
network Laplacian, so has `u` capped at `κ` on `R`. -/
theorem netLaplacian_cappedOn_nonpos (hc : IsCond G c) {u : V → ℝ} {R P : Set V} {κ : ℝ}
    (hRP : ∀ x ∈ R, ∀ y, G.Adj x y → y ∈ R ∪ P) (hP : ∀ y ∈ P, u y ≤ κ) {x : V}
    (hu : netLaplacian G c u x ≤ 0) : netLaplacian G c (cappedOn R u κ) x ≤ 0 := by
  by_cases hxR : x ∈ R
  · by_cases hux : u x ≤ κ
    · refine (netLaplacian_le_of_le hc (fun y _ => cappedOn_le R u κ y) ?_).trans hu
      rw [cappedOn_of_mem hxR, min_eq_left hux]
    · have hx : cappedOn R u κ x = κ := by
        rw [cappedOn_of_mem hxR, min_eq_right (le_of_not_ge hux)]
      refine netLaplacian_nonpos_of_le_self hc fun y hy => ?_
      rw [hx]
      exact cappedOn_le_of_mem_union hP (hRP x hxR y hy)
  · exact (netLaplacian_le_of_le hc (fun y _ => cappedOn_le R u κ y)
      (cappedOn_of_notMem hxR)).trans hu

end Network

namespace CellConfig

variable (H : CellConfig) (hH : H.IsCellConfiguration)
include hH

/-- **The perimeter bound for the hitting probability.** Let `u ≥ 0` be at least `1` on `I ∩ W`
and have nonpositive network Laplacian off `I`. Let every neighbour of a cell of `R` lie in `R` or
on the perimeter `P`, let `u ≤ κ` on `P`, and let `R` contain no cell of `I ∩ W`. Then from every
cell of `R ∪ P` the probability that the simple random walk on the cells visits `I` and first does
so in `W` is at most `κ`. -/
theorem chainLaw_hitEvent_le_of_perimeter [Countable H.cells] [H.graph.LocallyFinite]
    {I W : Set H.cells} {u : H.cells → ℝ} (hu0 : ∀ K, 0 ≤ u K) (huW : ∀ K ∈ I, K ∈ W → 1 ≤ u K)
    (hL : ∀ K, K ∉ I → netLaplacian H.graph (cellCond H) u K ≤ 0) {R P : Set H.cells} {κ : ℝ}
    (hκ : 0 ≤ κ) (hRP : ∀ K ∈ R, ∀ K', H.graph.Adj K K' → K' ∈ R ∪ P)
    (hP : ∀ K ∈ P, u K ≤ κ) (hRIW : ∀ K ∈ R, K ∈ I → K ∉ W) {K : H.cells} (hK : K ∈ R ∪ P) :
    @chainLaw _ _ (CellConfigSRW.kernel H) (CellConfigSRW.isMarkovKernel_kernel H hH) K
      (hitEvent I W) ≤ ENNReal.ofReal κ := by
  refine (chainLaw_kernel_hitEvent_le_of_netLaplacian_nonpos H hH (f := cappedOn R u κ)
    (cappedOn_nonneg hu0 hκ) (fun K' hK'I hK'W => ?_) (fun K' hK' => ?_) K).trans
    (ENNReal.ofReal_le_ofReal (cappedOn_le_of_mem_union hP hK))
  · have hK'R : K' ∉ R := fun h => hRIW K' h hK'I hK'W
    rw [cappedOn_of_notMem hK'R]
    exact huW K' hK'I hK'W
  · exact netLaplacian_cappedOn_nonpos (isCond_graph H hH) hRP hP (hL K' hK')

end CellConfig

end ReflectedGMS.GMS
