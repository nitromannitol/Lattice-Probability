import LatticeProb.Walk.ReflectedGMS.GMS.AnnulusGoodHit
import LatticeProb.Prob.CellConfigurations.CellConfigDiamSqDegreeSum
import LatticeProb.Prob.CellConfigurations.DyadicCellMass
import LatticeProb.Walk.CellWalks.CellConfigSRWChain

/-!
# Hitting a good cell from a window bound

The window step of the written proof of the uniform-start step of Gwynne–Miller–Sheffield
Theorem 3.10 (arXiv:1807.07515; "Uniform starting points for the GMS invariance principle",
section "From area fraction to all graph starts") controls, around a start `z` and at a scale
`a > 0`, three quantities: the sums `Σ_{H ∩ Q ≠ ∅} diam(H)² (π(H) + π*(H)) ≤ C s²` over the
squares `Q` of half side `s` centred at `z` (the bound (1)), the mesh, and the area of the bad
starting points. This file feeds them into the Dirichlet-principle bound
`CellConfig.chainLaw_hitEvent_le_of_annuli`.

## Main results

* `CellConfig.weight_cellCond_eq_pi`, `CellConfig.sum_inv_cellCond_eq_piStar`: the network weight
  of the cell graph is `π`, and the neighbour sum of the resistances is `π*`.
* `CellConfig.isSRWLaw_hitEvent_le_of_window`: from any cell containing `z`, the simple random walk
  visits `A₀ ∪ A₁` and first does so in `A₁` with probability at most `t`, where `A₀` are the good
  cells with `ρ(p(H)) ≤ a/2` and `A₁` the cells with `ρ(p(H)) ≥ a`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity
open LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

namespace CellConfig

variable {H : CellConfig}

/-! ### Coordinates -/

private theorem planeCoord_zero' (w : ℂ) : planeCoord w 0 = w.re := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 0 = w.re
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

private theorem planeCoord_one' (w : ℂ) : planeCoord w 1 = w.im := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 1 = w.im
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

/-- The square of half side `r` centred at `v` is the sup-norm ball `{ρ ≤ r}`. -/
theorem mem_cornerSquare_iff_boxRadius_le (v w : ℂ) (r : ℝ) :
    w ∈ cornerSquare (v.re - r) (v.im - r) (2 * r) ↔
      boxRadius (planeCoord v) (planeCoord w) ≤ r := by
  rw [mem_cornerSquare, boxRadius, planeCoord_zero', planeCoord_one', planeCoord_zero',
    planeCoord_one', max_le_iff, abs_le, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A cell meets the square of half side `r` centred at `v` exactly when one of its points has
`ρ ≤ r`. -/
theorem complexCells_inter_cornerSquare_nonempty_iff (K : H.cells) (v : ℂ) (r : ℝ) :
    (complexCells H K ∩ cornerSquare (v.re - r) (v.im - r) (2 * r)).Nonempty ↔
      ∃ x ∈ ((K : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ r := by
  constructor
  · rintro ⟨w, hwK, hwS⟩
    exact ⟨planeCoord w, (show planeCoord w ∈ ((K : Cell) : Set Plane) from hwK),
      (mem_cornerSquare_iff_boxRadius_le v w r).1 hwS⟩
  · rintro ⟨x, hxK, hx⟩
    refine ⟨planeCoord.symm x, ?_, ?_⟩
    · show planeCoord (planeCoord.symm x) ∈ ((K : Cell) : Set Plane)
      rwa [LinearIsometryEquiv.apply_symm_apply]
    · rw [mem_cornerSquare_iff_boxRadius_le, LinearIsometryEquiv.apply_symm_apply]
      exact hx

/-! ### The network weight and the resistance sum -/

/-- The network weight of the cell graph is `π(H) = Σ_{H'} c(H, H')`. -/
theorem weight_cellCond_eq_pi (hH : H.IsCellConfiguration) [H.graph.LocallyFinite]
    (K : H.cells) : weight H.graph (cellCond H) K = H.pi K := by
  have h0 : ∀ K' ∉ H.graph.neighborFinset K, H.c (K : Cell) (K' : Cell) = 0 := fun K' hK' =>
    (isCond_graph H hH).zero_of_not_adj (by rwa [SimpleGraph.mem_neighborFinset] at hK')
  show ∑ K' ∈ H.graph.neighborFinset K, H.c (K : Cell) (K' : Cell) =
    ∑' K' : H.cells, H.c (K : Cell) (K' : Cell)
  rw [tsum_eq_sum h0]

/-- The neighbour sum of the resistances of the cell graph is `π*(H) = Σ_{H'} c(H, H')⁻¹`. -/
theorem sum_inv_cellCond_eq_piStar (hH : H.IsCellConfiguration) [H.graph.LocallyFinite]
    (K : H.cells) : ∑ K' ∈ H.graph.neighborFinset K, (cellCond H K K')⁻¹ = H.piStar K := by
  have h0 : ∀ K' ∉ H.graph.neighborFinset K, (H.c (K : Cell) (K' : Cell))⁻¹ = 0 := fun K' hK' => by
    have h : cellCond H K K' = 0 :=
      (isCond_graph H hH).zero_of_not_adj (by rwa [SimpleGraph.mem_neighborFinset] at hK')
    show (cellCond H K K')⁻¹ = 0
    rw [h, inv_zero]
  show ∑ K' ∈ H.graph.neighborFinset K, (H.c (K : Cell) (K' : Cell))⁻¹ =
    ∑' K' : H.cells, (H.c (K : Cell) (K' : Cell))⁻¹
  rw [tsum_eq_sum h0]

/-! ### Square sums -/

/-- A finite family of cells meeting the square of half side `r` centred at `v` has
`Σ diam(H)² (π(H) + π*(H))` at most the square sum `diamSqDegreeSum`. -/
theorem ofReal_sum_diamSq_le_diamSqDegreeSum (hH : H.IsCellConfiguration) (v : ℂ) (r : ℝ)
    (F : Finset H.cells)
    (hF : ∀ K ∈ F, ∃ x ∈ ((K : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ r) :
    ENNReal.ofReal (∑ K ∈ F, Metric.diam ((K : Cell) : Set Plane) ^ 2 *
        (H.pi K + H.piStar K)) ≤
      diamSqDegreeSum H (cornerSquare (v.re - r) (v.im - r) (2 * r)) := by
  classical
  have hnn : ∀ K ∈ F, 0 ≤ Metric.diam ((K : Cell) : Set Plane) ^ 2 * (H.pi K + H.piStar K) :=
    fun K _ => mul_nonneg (sq_nonneg _)
      (add_nonneg (LatticeProb.CellConfigCappedSquare.pi_nonneg hH _)
        (LatticeProb.CellConfigCappedSquare.piStar_nonneg hH _))
  rw [ENNReal.ofReal_sum_of_nonneg hnn, diamSqDegreeSum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun K hK => ?_)) (ENNReal.sum_le_tsum F)
  rw [Set.indicator_of_mem (show K ∈ {K' : H.cells | (complexCells H K' ∩
      cornerSquare (v.re - r) (v.im - r) (2 * r)).Nonempty} from
    (complexCells_inter_cornerSquare_nonempty_iff K v r).2 (hF K hK))]
  rfl

/-! ### The hitting bound -/

open scoped Classical in
/-- **Hitting a good cell from a window bound** (window step of the written proof of the
uniform-start step of GMS Theorem 3.10, arXiv:1807.07515, "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts"). Let `ρ` be the sup-norm
distance to `z = v`, `0 < J`, and suppose that the cells meeting `Q_{2a} = {ρ ≤ 2a}` have diameters
`< a 8^{-J} / 2`, that every square of half side `r ∈ [2 a 8^{-J}, 2a]` centred at `z` has
`Σ_{H ∩ Q ≠ ∅} diam(H)² (π(H) + π*(H)) ≤ C r²`, that the points `x` of `Q_{a/4}` off a set of area
`< (a 8^{-J})²` satisfy `G x`, each such point lying in a good cell, and `64 C ≤ t √J`. Then from
any cell containing `z` the simple random walk visits `A₀ ∪ A₁` and first does so in `A₁` with
probability at most `t`, where `A₀` are the good cells with `ρ(p(H)) ≤ a/2` and `A₁` the cells
with `ρ(p(H)) ≥ a`. -/
theorem isSRWLaw_hitEvent_le_of_window [Countable H.cells] (hH : H.IsCellConfiguration)
    (hL : H.LineConnected) (v : ℂ) {a : ℝ} (ha : 0 < a)
    (p : H.cells → Plane) (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane))
    {J : ℕ} (hJ : 0 < J)
    (hmesh : ∀ K : H.cells,
      (∃ x ∈ ((K : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ 2 * a) →
        Metric.diam ((K : Cell) : Set Plane) < a / 8 ^ J / 2)
    {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ r : ℝ, 2 * (a / 8 ^ J) ≤ r → r ≤ 2 * a →
      diamSqDegreeSum H (cornerSquare (v.re - r) (v.im - r) (2 * r)) ≤
        ENNReal.ofReal (C * r ^ 2))
    (good : H.cells → Prop) (G : Plane → Prop)
    (hG : ∀ x, G x → ∃ K : H.cells, x ∈ ((K : Cell) : Set Plane) ∧ good K)
    (hbad : volume {w : ℂ | boxRadius (planeCoord v) (planeCoord w) ≤ a / 4 ∧
        ¬ G (planeCoord w)} < ENNReal.ofReal ((a / 8 ^ J) ^ 2))
    {t : ℝ} (ht : 0 < t) (hCt : 64 * C ≤ t * Real.sqrt J)
    {K : H.cells} (hK : planeCoord v ∈ ((K : Cell) : Set Plane))
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K Q) :
    Q (hitEvent ({K' | good K' ∧ boxRadius (planeCoord v) (p K') ≤ a / 2} ∪
        {K' | a ≤ boxRadius (planeCoord v) (p K')}) {K' | a ≤ boxRadius (planeCoord v) (p K')}) ≤
      ENNReal.ofReal t := by
  let _ : H.graph.LocallyFinite := graphLocallyFinite H hH
  -- the square sums at the admissible radii
  have hsq : ∀ (r : ℝ) (F : Finset H.cells),
      (∀ K' ∈ F, ∃ x ∈ ((K' : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ r) →
      2 * (a / 8 ^ J) ≤ r → r ≤ 2 * a →
      ∑ K' ∈ F, Metric.diam ((K' : Cell) : Set Plane) ^ 2 * (H.pi K' + H.piStar K') ≤
        C * r ^ 2 := fun r F hF hr1 hr2 =>
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg r))).1
      ((ofReal_sum_diamSq_le_diamSqDegreeSum hH v r F hF).trans (hsum r hr1 hr2))
  have ha8 : ∀ i : ℕ, 2 * (a / 8 ^ i) ≤ 2 * a := fun i => by
    have h := div_eight_pow_le_of_le ha.le (Nat.zero_le i)
    rw [pow_zero, div_one] at h
    linarith
  -- the cells meeting `Q_{2a}`
  have hfin : {K' : H.cells | (complexCells H K' ∩
      cornerSquare (v.re - 2 * a) (v.im - 2 * a) (2 * (2 * a))).Nonempty}.Finite :=
    (locallyFinite_complexCells hH).finite_nonempty_inter_compact (isCompact_cornerSquare _ _ _)
  have hmemS : ∀ K' : H.cells, K' ∈ hfin.toFinset ↔
      ∃ x ∈ ((K' : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ 2 * a := fun K' =>
    (Set.Finite.mem_toFinset _).trans (complexCells_inter_cornerSquare_nonempty_iff K' v (2 * a))
  -- the bad set in `Plane`
  have hBad : volume {x : Plane | boxRadius (planeCoord v) x ≤ a / 4 ∧ ¬ G x} <
      ENNReal.ofReal ((a / 8 ^ J) ^ 2) := by
    rw [← measurePreserving_planeCoordMeas.measure_preimage_equiv]
    exact hbad
  rw [CellConfigSRW.eq_walkLaw_of_isSRWLaw H hH hQ]
  refine chainLaw_hitEvent_le_of_annuli hH hL (planeCoord v) ha p hp
    (len := fun K' : H.cells => Metric.diam ((K' : Cell) : Set Plane))
    (fun _ => Metric.diam_nonneg)
    (fun K' x hx y hy => Metric.dist_le_diam_of_mem (K' : Cell).isCompact.isBounded hx hy)
    hfin.toFinset (fun K' x hx hxr => (hmemS K').2 ⟨x, hx, hxr⟩) hJ
    (fun K' hK' => hmesh K' ((hmemS K').1 hK')) (C := 4 * C) (by linarith) ?_ ?_ good
    {x : Plane | boxRadius (planeCoord v) x ≤ a / 4 ∧ ¬ G x} hBad
    (fun x hx hxB => hG x (Classical.byContradiction fun hGx => hxB ⟨hx, hGx⟩)) ht
    (by linarith) hK
  · -- the sum over `Q_{2a}`
    have h2 := hsq (2 * a) hfin.toFinset (fun K' hK' => (hmemS K').1 hK') (ha8 J) le_rfl
    calc ∑ K' ∈ hfin.toFinset, Metric.diam ((K' : Cell) : Set Plane) ^ 2 *
          weight H.graph (cellCond H) K'
        = ∑ K' ∈ hfin.toFinset, Metric.diam ((K' : Cell) : Set Plane) ^ 2 * H.pi K' :=
          Finset.sum_congr rfl fun K' _ => by rw [weight_cellCond_eq_pi hH K']
      _ ≤ ∑ K' ∈ hfin.toFinset, Metric.diam ((K' : Cell) : Set Plane) ^ 2 *
          (H.pi K' + H.piStar K') :=
          Finset.sum_le_sum fun K' _ => mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (LatticeProb.CellConfigCappedSquare.piStar_nonneg hH _))
            (sq_nonneg _)
      _ ≤ C * (2 * a) ^ 2 := h2
      _ = 4 * C * a ^ 2 := by ring
  · -- the sums over the annuli
    intro i hi
    obtain ⟨_, hiJ⟩ := Finset.mem_Icc.1 hi
    have hr1 : 2 * (a / 8 ^ J) ≤ 2 * (a / 8 ^ i) := by
      have := div_eight_pow_le_of_le ha.le hiJ
      linarith
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun K' _ =>
      (?_ : _ = Metric.diam ((K' : Cell) : Set Plane) ^ 2 * H.piStar K'))) ?_
    · rw [← sum_inv_cellCond_eq_piStar hH K', Finset.mul_sum]
      exact Finset.sum_congr rfl fun K'' _ => div_eq_mul_inv _ _
    · have hrle : ∀ K' : H.cells, Metric.diam ((K' : Cell) : Set Plane) ^ 2 * H.piStar K' ≤
          Metric.diam ((K' : Cell) : Set Plane) ^ 2 * (H.pi K' + H.piStar K') := fun K' =>
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (LatticeProb.CellConfigCappedSquare.pi_nonneg hH (K' : Cell)))
          (sq_nonneg _)
      refine le_trans (Finset.sum_le_sum fun K' _ => hrle K') ?_
      refine (hsq (2 * (a / 8 ^ i)) _ (fun K' hK' => ?_) hr1 (ha8 i)).trans_eq (by ring)
      obtain ⟨x, hx, -, hx2⟩ := (Finset.mem_filter.1 hK').2
      exact ⟨x, hx, hx2⟩

end CellConfig

end ReflectedGMS.GMS
