import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LatticeProb.Bonanno.ReflectedGMS.GMS.SquareBoundaryCells
import LatticeProb.Bonanno.ReflectedGMS.GMS.PathIncrementBound
import LatticeProb.Bonanno.ReflectedGMS.GMS.CellNetworkHitBound

/-!
# Choosing the radius of a good perimeter

Let `u` be a function on the cells of a cell configuration `H` with small Dirichlet energy on the
cells meeting the square annulus `r ≤ ρ ≤ 2r` around `z`, where `ρ(x) = max(|x₀ - z₀|, |x₁ - z₁|)`.
For `s ∈ [r, 2r]` let `V(s)` be the variation of `u` over the edges whose two cells both meet the
boundary `{ρ = s}` of the square `Q_s`. A given cell meets these boundaries for a set of `s` of
length at most its diameter `d_H`, so integrating and using the Cauchy–Schwarz inequality with
the weights `c_e` and `c_e⁻¹`,

`∫_r^{2r} V(s) ds ≤ (Σ_e c_e |u(H) - u(H')|²)^{1/2} (Σ_H d_H² π*(H))^{1/2}`.

The radii `s` for which no good cell meets `{ρ = s}` have length at most the bad area divided by
`2r`, since the right sides `z + (s, [-r, r])` of their squares are disjoint vertical segments
covered by bad points. Hence some `s ∈ [r, 2r]` has a good cell on the boundary of `Q_s` and a small
variation `V(s)`.

This is the step "Let `V(s)` be the sum of `|u(H) - u(H')|` over edges with both cells meeting
`∂Q_s`. ... Thus for large `k` one can choose `s ∈ [r, 2r]` with a good cell on the perimeter and
`V(s) ≤ C/√J`" of the written proof of the uniform-start step of GMS Theorem 3.10
(arXiv:1807.07515; "Uniform starting points for the GMS invariance principle", section "From area
fraction to all graph starts").

## Main results

* `exists_radius_notMem_lt`: the choice of a radius on the line (Markov inequality).
* `lintegral_edgeVariation_filter_le`: the integral of the variation over the moving sets.
* `sum_sum_unitCond_mul_le_sqrt`: the Cauchy–Schwarz bound with the weights `c_e`, `c_e⁻¹`.
* `volume_inter_Icc_mul_le_volume`: the vertical slice bound for the bad radii.
* `CellConfig.exists_boundaryRadius_good_edgeVariation_lt`: the good perimeter with small variation.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network

/-! ### Choosing a radius on the line -/

/-- **Choosing a radius.** If `∫_r^{2r} V ≤ r t / 4` and the set `B` of excluded radii has length
`< r / 2` in `[r, 2r]`, some radius `s ∈ [r, 2r]` outside `B` has `V(s) < t` (Markov inequality). -/
theorem exists_radius_notMem_lt {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {V : ℝ → ℝ≥0∞}
    (hV : Measurable V) (hint : ∫⁻ s in Icc r (2 * r), V s ≤ ENNReal.ofReal (r * t / 4))
    {B : Set ℝ} (hB : volume (B ∩ Icc r (2 * r)) < ENNReal.ofReal (r / 2)) :
    ∃ s ∈ Icc r (2 * r), s ∉ B ∧ V s < ENNReal.ofReal t := by
  by_contra hcon
  have key : ∀ s ∈ Icc r (2 * r), s ∉ B → ENNReal.ofReal t ≤ V s :=
    fun s hs hsB => le_of_not_gt fun h => hcon ⟨s, hs, hsB, h⟩
  have hsub : Icc r (2 * r) ⊆
      (B ∩ Icc r (2 * r)) ∪ ({s | ENNReal.ofReal t ≤ V s} ∩ Icc r (2 * r)) := by
    intro s hs
    by_cases hsB : s ∈ B
    · exact Or.inl ⟨hsB, hs⟩
    · exact Or.inr ⟨key s hs hsB, hs⟩
  have hmarkov : volume ({s | ENNReal.ofReal t ≤ V s} ∩ Icc r (2 * r)) ≤
      ENNReal.ofReal (r / 4) := by
    have h := meas_ge_le_lintegral_div (μ := volume.restrict (Icc r (2 * r))) hV.aemeasurable
      (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' measurableSet_Icc] at h
    refine h.trans ?_
    calc (∫⁻ s in Icc r (2 * r), V s) / ENNReal.ofReal t
        ≤ ENNReal.ofReal (r * t / 4) / ENNReal.ofReal t := ENNReal.div_le_div_right hint _
      _ = ENNReal.ofReal (r / 4) := by
        rw [← ENNReal.ofReal_div_of_pos ht, div_right_comm, mul_div_assoc, div_self ht.ne',
          mul_one]
  have hvol : volume (Icc r (2 * r)) = ENNReal.ofReal r := by
    rw [Real.volume_Icc, show 2 * r - r = r by ring]
  have h1 : volume (Icc r (2 * r)) ≤ volume (B ∩ Icc r (2 * r)) +
      volume ({s | ENNReal.ofReal t ≤ V s} ∩ Icc r (2 * r)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hvol] at h1
  have h2 : ENNReal.ofReal r < ENNReal.ofReal (r / 2 + r / 4) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ENNReal.ofReal r
        ≤ volume (B ∩ Icc r (2 * r)) + volume ({s | ENNReal.ofReal t ≤ V s} ∩ Icc r (2 * r)) := h1
      _ ≤ volume (B ∩ Icc r (2 * r)) + ENNReal.ofReal (r / 4) := by gcongr
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 4) :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hB
  have h3 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2
  linarith

/-! ### The variation over moving sets of vertices -/

section Network

variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- The variation of `u` over the edges inside the vertices `y ∈ T` with `s ∈ img y`, as a sum of
indicators of `img y ∩ img y'`. -/
theorem ofReal_edgeVariation_filter (u : V → ℝ) (T : Finset V) (img : V → Set ℝ) (s : ℝ) :
    ENNReal.ofReal (edgeVariation G (T.filter fun y => s ∈ img y) u) =
      ∑ y ∈ T, ∑ y' ∈ T, (img y ∩ img y').indicator
        (fun _ => ENNReal.ofReal (unitCond G y y' * |u y - u y'|)) s := by
  have hw : ∀ y y', 0 ≤ unitCond G y y' * |u y - u y'| := fun y y' =>
    mul_nonneg (isCond_unitCond.nonneg y y') (abs_nonneg _)
  rw [edgeVariation, ENNReal.ofReal_sum_of_nonneg
    (fun y _ => Finset.sum_nonneg fun y' _ => hw y y'), Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : s ∈ img y
  · rw [ite_eq_left hy, ENNReal.ofReal_sum_of_nonneg (fun y' _ => hw y y'), Finset.sum_filter]
    refine Finset.sum_congr rfl fun y' _ => ?_
    by_cases hy' : s ∈ img y'
    · rw [ite_eq_left hy', indicator_of_mem (show s ∈ img y ∩ img y' from ⟨hy, hy'⟩)]
    · rw [ite_eq_right hy', indicator_of_notMem (show s ∉ img y ∩ img y' from fun h => hy' h.2)]
  · rw [ite_eq_right hy]
    exact (Finset.sum_eq_zero fun y' _ =>
      indicator_of_notMem (show s ∉ img y ∩ img y' from fun h => hy h.1) _).symm

open scoped Classical in
theorem measurable_ofReal_edgeVariation_filter (u : V → ℝ) (T : Finset V) {img : V → Set ℝ}
    (himg : ∀ y, MeasurableSet (img y)) :
    Measurable fun s => ENNReal.ofReal (edgeVariation G (T.filter fun y => s ∈ img y) u) := by
  have h : (fun s => ENNReal.ofReal (edgeVariation G (T.filter fun y => s ∈ img y) u)) =
      fun s => ∑ y ∈ T, ∑ y' ∈ T, (img y ∩ img y').indicator
        (fun _ => ENNReal.ofReal (unitCond G y y' * |u y - u y'|)) s :=
    funext fun s => ofReal_edgeVariation_filter u T img s
  rw [h]
  exact Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun y' _ =>
    measurable_const.indicator ((himg y).inter (himg y'))

open scoped Classical in
/-- **The integral of the variation over moving sets.** If `img y` has length at most `len y`,
then `∫ V(s) ds ≤ Σ_{y, y' ∈ T, y ∼ y'} |u y - u y'| len y`, where `V(s)` is the variation of `u`
over the edges inside `{y ∈ T : s ∈ img y}`. -/
theorem lintegral_edgeVariation_filter_le (u : V → ℝ) (T : Finset V) {img : V → Set ℝ}
    (himg : ∀ y, MeasurableSet (img y)) {len : V → ℝ} (hlen0 : ∀ y, 0 ≤ len y)
    (hlen : ∀ y ∈ T, volume (img y) ≤ ENNReal.ofReal (len y)) :
    ∫⁻ s, ENNReal.ofReal (edgeVariation G (T.filter fun y => s ∈ img y) u) ≤
      ENNReal.ofReal (∑ y ∈ T, ∑ y' ∈ T, unitCond G y y' * |u y - u y'| * len y) := by
  have hw : ∀ y y', 0 ≤ unitCond G y y' * |u y - u y'| := fun y y' =>
    mul_nonneg (isCond_unitCond.nonneg y y') (abs_nonneg _)
  calc ∫⁻ s, ENNReal.ofReal (edgeVariation G (T.filter fun y => s ∈ img y) u)
      = ∫⁻ s, ∑ y ∈ T, ∑ y' ∈ T, (img y ∩ img y').indicator
          (fun _ => ENNReal.ofReal (unitCond G y y' * |u y - u y'|)) s :=
        lintegral_congr fun s => ofReal_edgeVariation_filter u T img s
    _ = ∑ y ∈ T, ∑ y' ∈ T,
          ENNReal.ofReal (unitCond G y y' * |u y - u y'|) * volume (img y ∩ img y') := by
        rw [lintegral_finsetSum _ fun y _ => Finset.measurable_fun_sum _ fun y' _ =>
          measurable_const.indicator ((himg y).inter (himg y'))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [lintegral_finsetSum _ fun y' _ =>
          measurable_const.indicator ((himg y).inter (himg y'))]
        exact Finset.sum_congr rfl fun y' _ =>
          lintegral_indicator_const ((himg y).inter (himg y')) _
    _ ≤ ∑ y ∈ T, ∑ y' ∈ T,
          ENNReal.ofReal (unitCond G y y' * |u y - u y'|) * ENNReal.ofReal (len y) :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun y' _ =>
          mul_le_mul' le_rfl ((measure_mono inter_subset_left).trans (hlen y hy))
    _ = ENNReal.ofReal (∑ y ∈ T, ∑ y' ∈ T, unitCond G y y' * |u y - u y'| * len y) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun y _ => Finset.sum_nonneg fun y' _ => mul_nonneg (hw y y') (hlen0 y))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun y' _ => mul_nonneg (hw y y') (hlen0 y))]
        exact Finset.sum_congr rfl fun y' _ => (ENNReal.ofReal_mul (hw y y')).symm

variable [G.LocallyFinite] {c : V → V → ℝ}

/-- Restricting a sum weighted by the unit conductance to the neighbours. -/
theorem sum_unitCond_mul_le (T : Finset V) (y : V) {f : V → ℝ} (hf : ∀ y', 0 ≤ f y') :
    ∑ y' ∈ T, unitCond G y y' * f y' ≤ ∑ y' ∈ G.neighborFinset y, f y' := by
  classical
  calc ∑ y' ∈ T, unitCond G y y' * f y' = ∑ y' ∈ T.filter (G.Adj y), f y' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases h : G.Adj y y' <;> simp [unitCond, h]
    _ ≤ ∑ y' ∈ G.neighborFinset y, f y' :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun y' hy' => (G.mem_neighborFinset y y').2 (Finset.mem_filter.1 hy').2)
          (fun y' _ _ => hf y')

/-- **Cauchy–Schwarz with the weights `c_e` and `c_e⁻¹`.**
`Σ_{y, y' ∈ T, y ∼ y'} |u y - u y'| len y ≤ (Σ_{y ∈ T, y' ∼ y} c (u y - u y')²)^{1/2}
(Σ_{y ∈ T, y' ∼ y} len y² / c)^{1/2}`. -/
theorem sum_sum_unitCond_mul_le_sqrt (hc : IsCond G c) (u : V → ℝ) (T : Finset V) {len : V → ℝ}
    (hlen0 : ∀ y, 0 ≤ len y) :
    ∑ y ∈ T, ∑ y' ∈ T, unitCond G y y' * |u y - u y'| * len y ≤
      Real.sqrt (energyOn G c T u) *
        Real.sqrt (∑ y ∈ T, ∑ y' ∈ G.neighborFinset y, len y ^ 2 / c y y') := by
  calc ∑ y ∈ T, ∑ y' ∈ T, unitCond G y y' * |u y - u y'| * len y
      ≤ ∑ y ∈ T, ∑ y' ∈ G.neighborFinset y, |u y - u y'| * len y := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h := sum_unitCond_mul_le (G := G) T y (f := fun y' => |u y - u y'| * len y)
          (fun y' => mul_nonneg (abs_nonneg _) (hlen0 y))
        simpa only [mul_assoc] using h
    _ = ∑ p ∈ T.sigma fun y => G.neighborFinset y,
          (Real.sqrt (c p.1 p.2) * |u p.1 - u p.2|) * (len p.1 / Real.sqrt (c p.1 p.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' hy' => ?_
        have hpos : 0 < Real.sqrt (c y y') :=
          Real.sqrt_pos.2 (hc.pos ((G.mem_neighborFinset y y').1 hy'))
        have hinv : Real.sqrt (c y y') * (Real.sqrt (c y y'))⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        linear_combination (-(|u y - u y'| * len y)) * hinv
    _ ≤ Real.sqrt (∑ p ∈ T.sigma fun y => G.neighborFinset y,
            (Real.sqrt (c p.1 p.2) * |u p.1 - u p.2|) ^ 2) *
          Real.sqrt (∑ p ∈ T.sigma fun y => G.neighborFinset y,
            (len p.1 / Real.sqrt (c p.1 p.2)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (energyOn G c T u) *
          Real.sqrt (∑ y ∈ T, ∑ y' ∈ G.neighborFinset y, len y ^ 2 / c y y') := by
        rw [energyOn_eq_sum, Finset.sum_sigma, Finset.sum_sigma]
        congr 2
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [mul_pow, Real.sq_sqrt (hc.nonneg y y'), sq_abs]
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [div_pow, Real.sq_sqrt (hc.nonneg y y')]

end Network

/-! ### The vertical slices of the bad radii -/

/-- **The slice bound.** If for every radius `s ∈ B ∩ [r, 2r]` every point `x` with
`x₀ - z₀ = s` and `|x₁ - z₁| ≤ r` lies in `Bad`, then `|B ∩ [r, 2r]| · 2r ≤ |Bad|`. -/
theorem volume_inter_Icc_mul_le_volume (z : Plane) (r : ℝ) (B : Set ℝ) (Bad : Set Plane)
    (hslice : ∀ s ∈ B ∩ Icc r (2 * r), ∀ x : Plane, x 0 - z 0 = s → |x 1 - z 1| ≤ r → x ∈ Bad) :
    volume (B ∩ Icc r (2 * r)) * ENNReal.ofReal (2 * r) ≤ volume Bad := by
  let ψ : (Fin 2 → ℝ) → Plane := fun v => z + WithLp.toLp 2 v
  have hψ : MeasurePreserving ψ volume volume :=
    (measurePreserving_add_left volume z).comp (PiLp.volume_preserving_toLp (Fin 2))
  have hS : volume (Set.pi univ ![B ∩ Icc r (2 * r), Icc (-r) r]) =
      volume (B ∩ Icc r (2 * r)) * ENNReal.ofReal (2 * r) := by
    rw [volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    show volume (B ∩ Icc r (2 * r)) * volume (Icc (-r) r) = _
    rw [Real.volume_Icc, show r - -r = 2 * r by ring]
  have hsub : Set.pi univ ![B ∩ Icc r (2 * r), Icc (-r) r] ⊆ ψ ⁻¹' Bad := by
    intro v hv
    have h0 : v 0 ∈ B ∩ Icc r (2 * r) := hv 0 (mem_univ _)
    have h1 : v 1 ∈ Icc (-r) r := hv 1 (mem_univ _)
    have e0 : ψ v 0 - z 0 = v 0 := by simp [ψ]
    have e1 : ψ v 1 - z 1 = v 1 := by simp [ψ]
    refine hslice (v 0) h0 (ψ v) e0 ?_
    rw [e1]
    exact abs_le.2 h1
  calc volume (B ∩ Icc r (2 * r)) * ENNReal.ofReal (2 * r)
      = volume (Set.pi univ ![B ∩ Icc r (2 * r), Icc (-r) r]) := hS.symm
    _ ≤ volume (ψ ⁻¹' Bad) := measure_mono hsub
    _ ≤ volume (ψ ⁻¹' toMeasurable volume Bad) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = volume (toMeasurable volume Bad) :=
        hψ.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = volume Bad := measure_toMeasurable _

/-! ### The good perimeter with small variation -/

namespace CellConfig

variable {H : CellConfig}

/-- The radii `s` for which a cell meets the boundary `{ρ = s}` form the image of the cell under
`ρ`. -/
theorem mem_boundaryCells_iff_mem_image {z : Plane} {s : ℝ} {K : H.cells} :
    K ∈ H.boundaryCells z s ↔ s ∈ boxRadius z '' ((K : Cell) : Set Plane) :=
  Iff.rfl

/-- The set of radii `s` for which a cell meets `{ρ = s}` has length at most any bound `len` on
the distances between points of the cell. -/
theorem volume_image_boxRadius_le (z : Plane) (K : H.cells) {len : ℝ}
    (hlen : ∀ x ∈ ((K : Cell) : Set Plane), ∀ y ∈ ((K : Cell) : Set Plane), dist x y ≤ len) :
    volume (boxRadius z '' ((K : Cell) : Set Plane)) ≤ ENNReal.ofReal len := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((abs_boxRadius_sub_le z x y).trans (hlen x hx y hy))

open scoped Classical in
/-- **A good perimeter with small variation.** Let `u` have energy at most `E` on the finite set
`T` of cells, let `len K` bound the distances inside `K ∈ T`, with
`Σ_{K ∈ T} Σ_{K' ∼ K} len K² / c(K, K') ≤ M`, and let `√E √M ≤ r t / 4`. Let the points `x` with
`ρ(x) ≤ 2r` off a set `Bad` of area `< r²` lie in good cells. Then some `s ∈ [r, 2r]` has a good
cell meeting the boundary `{ρ = s}` of the square `Q_s` and the variation of `u` over the edges
of `T` between cells meeting `{ρ = s}` is `< t`. -/
theorem exists_boundaryRadius_good_edgeVariation_lt (hH : H.IsCellConfiguration)
    [H.graph.LocallyFinite] (z : Plane) {r t E M : ℝ} (hr : 0 < r) (ht : 0 < t)
    (u : H.cells → ℝ) (T : Finset H.cells) {len : H.cells → ℝ} (hlen0 : ∀ K, 0 ≤ len K)
    (hlen : ∀ K ∈ T, ∀ x ∈ ((K : Cell) : Set Plane), ∀ y ∈ ((K : Cell) : Set Plane),
      dist x y ≤ len K)
    (hE : energyOn H.graph (cellCond H) T u ≤ E)
    (hM : ∑ K ∈ T, ∑ K' ∈ H.graph.neighborFinset K, len K ^ 2 / cellCond H K K' ≤ M)
    (hEM : Real.sqrt E * Real.sqrt M ≤ r * t / 4)
    (good : H.cells → Prop) (Bad : Set Plane) (hBad : volume Bad < ENNReal.ofReal (r ^ 2))
    (hgood : ∀ x : Plane, boxRadius z x ≤ 2 * r → x ∉ Bad →
      ∃ K : H.cells, x ∈ ((K : Cell) : Set Plane) ∧ good K) :
    ∃ s ∈ Icc r (2 * r), (∃ K ∈ H.boundaryCells z s, good K) ∧
      edgeVariation H.graph (T.filter fun K => K ∈ H.boundaryCells z s) u < t := by
  have himg : ∀ K : H.cells, MeasurableSet (boxRadius z '' ((K : Cell) : Set Plane)) :=
    fun K => ((K : Cell).isCompact.image (continuous_boxRadius z)).measurableSet
  -- the integral of the variation
  have hint : ∫⁻ s in Icc r (2 * r), ENNReal.ofReal (edgeVariation H.graph
      (T.filter fun K => s ∈ boxRadius z '' ((K : Cell) : Set Plane)) u) ≤
        ENNReal.ofReal (r * t / 4) := by
    refine (setLIntegral_le_lintegral _ _).trans
      ((lintegral_edgeVariation_filter_le u T himg hlen0
        fun K hK => volume_image_boxRadius_le z K (hlen K hK)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ((sum_sum_unitCond_mul_le_sqrt (isCond_graph H hH) u T
      hlen0).trans (le_trans ?_ hEM))
    exact mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  -- the bad radii
  let B : Set ℝ := {s | ∀ K ∈ H.boundaryCells z s, ¬ good K}
  have hslice : ∀ s ∈ B ∩ Icc r (2 * r), ∀ x : Plane, x 0 - z 0 = s → |x 1 - z 1| ≤ r →
      x ∈ Bad := by
    intro s hs x hx0 hx1
    have hsB : ∀ K ∈ H.boundaryCells z s, ¬ good K := hs.1
    by_contra hxBad
    have hρ : boxRadius z x = s := by
      rw [boxRadius, hx0, abs_of_nonneg (hr.le.trans hs.2.1)]
      exact max_eq_left (hx1.trans hs.2.1)
    obtain ⟨K, hxK, hK⟩ := hgood x (hρ.le.trans hs.2.2) hxBad
    exact hsB K ⟨x, hxK, hρ⟩ hK
  have hBvol : volume (B ∩ Icc r (2 * r)) < ENNReal.ofReal (r / 2) := by
    have h := (volume_inter_Icc_mul_le_volume z r B Bad hslice).trans_lt hBad
    have h2r : ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (r / 2) * ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h2r] at h
    exact lt_of_not_ge fun hge => (not_le.2 h) (mul_le_mul' hge le_rfl)
  obtain ⟨s, hs, hsB, hVs⟩ := exists_radius_notMem_lt hr ht
    (measurable_ofReal_edgeVariation_filter u T himg) hint hBvol
  refine ⟨s, hs, ?_, (ENNReal.ofReal_lt_ofReal_iff ht).1 hVs⟩
  by_contra hcon
  exact hsB (show ∀ K ∈ H.boundaryCells z s, ¬ good K from fun K hK hg => hcon ⟨K, hK, hg⟩)

end CellConfig

end ReflectedGMS.GMS
