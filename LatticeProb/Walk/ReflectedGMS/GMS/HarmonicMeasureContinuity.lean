import LatticeProb.Walk.ReflectedGMS.GMS.OriginParentBlock
import LatticeProb.Prob.LevyProkhorovDistance.LevyProkhorovMaps
import LatticeProb.Prob.LevyProkhorovDistance.StoppedPathCoupling

/-!
# Continuity of the Euclidean harmonic measure in the base point

The proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) uses "the
continuity of Euclidean harmonic measure with respect to the base point". This module proves it
in the Lévy–Prokhorov metric at every base point `z` at which almost every Brownian path is a
point of joint continuity of the exit point (`ExitPointContinuousAt`), and uniformly on compact
sets of such base points.

* `tendsto_levyProkhorovDist_euclideanHarmonicMeasure`: sequential continuity at one base point;
* `exists_pos_forall_levyProkhorovDist_euclideanHarmonicMeasure_lt`: uniform continuity on a
  compact set of base points;
* `levyProkhorovEDist_euclideanHarmonicMeasure_sub_preimage_le`: translating the domain and both
  base points by the same vector does not increase the distance;
* `levyProkhorovEDist_map_const_add_le`: translating a law by two vectors at distance less
  than `r` gives two laws at distance at most `r`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open ReflectedGMS.StatementIngredients

noncomputable section

/-- The harmonic measure of `∂U` seen from `z` is a probability measure, for open `U`. -/
theorem isProbabilityMeasure_euclideanHarmonicMeasure (target : AnisotropicBrownianTarget)
    {U : Set Plane} (hU : IsOpen U) (z : Plane) :
    IsProbabilityMeasure (euclideanHarmonicMeasure target U z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_exitPointFrom_path hU z).aemeasurable).2
    inferInstance

/-- **Continuity of harmonic measure in the base point.** If almost every Brownian path is a
point of joint continuity of the exit point from `U` at the start `z`, then the harmonic measure
of `∂U` seen from `zs n` converges in the Lévy–Prokhorov metric to the harmonic measure seen
from `z` whenever `zs n → z`. -/
theorem tendsto_levyProkhorovDist_euclideanHarmonicMeasure {target : AnisotropicBrownianTarget}
    {U : Set Plane} (hU : IsOpen U) {z : Plane} (hcont : ExitPointContinuousAt target U z)
    {zs : ℕ → Plane} (hzs : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n => levyProkhorovDist (euclideanHarmonicMeasure target U (zs n))
      (euclideanHarmonicMeasure target U z)) atTop (𝓝 0) := by
  have hP := isProbabilityMeasure_euclideanHarmonicMeasure target hU
  let Ps : ℕ → ProbabilityMeasure Plane := fun n => ⟨_, hP (zs n)⟩
  let P : ProbabilityMeasure Plane := ⟨_, hP z⟩
  have hT : Tendsto Ps atTop (𝓝 P) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro G
    simp only [Ps, P, ProbabilityMeasure.coe_mk]
    have key := tendsto_integral_comp_of_continuousAt_param (exitPointFrom U)
      (fun x => measurable_exitPointFrom_path hU x) hzs
      (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))
      (fun _ => (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)))
      (fun _ => tendsto_const_nhds) hcont G
    have h0 : ∀ x : Plane, ∫ y, G y ∂(euclideanHarmonicMeasure target U x) =
        ∫ ω, G (exitPointFrom U x ω)
          ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) := fun x =>
      integral_map (measurable_exitPointFrom_path hU x).aemeasurable
        G.continuous.measurable.aestronglyMeasurable
    simp only [h0]
    exact key
  have hfin := LatticeProb.tendsto_levyProkhorovDist_of_tendsto_probabilityMeasure hT
  simpa only [Ps, P, ProbabilityMeasure.coe_mk] using hfin

/-- **Uniform continuity of harmonic measure in the base point on compact sets.** If almost every
Brownian path is a point of joint continuity of the exit point from `U` at every start of a
compact set `Z`, then for every `η > 0` there is `ρ > 0` such that the harmonic measures of `∂U`
seen from two points of `Z` at distance less than `ρ` are at Lévy–Prokhorov distance less
than `η`. -/
theorem exists_pos_forall_levyProkhorovDist_euclideanHarmonicMeasure_lt
    {target : AnisotropicBrownianTarget} {U : Set Plane} (hU : IsOpen U) {Z : Set Plane}
    (hZ : IsCompact Z) (hcont : ∀ z ∈ Z, ExitPointContinuousAt target U z) {η : ℝ}
    (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Z, ∀ z' ∈ Z, dist z z' < ρ →
      levyProkhorovDist (euclideanHarmonicMeasure target U z)
        (euclideanHarmonicMeasure target U z') < η := by
  by_contra hne
  push Not at hne
  choose zs hzs zs' hzs' hd hge using fun n : ℕ =>
    hne (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hZ.tendsto_subseq hzs
  have hd0 : Tendsto (fun n => dist (zs (φ n)) (zs' (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg) (fun n => (hd (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hlim' : Tendsto (fun n => zs' (φ n)) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_dist hlim hd0
  have h1 := tendsto_levyProkhorovDist_euclideanHarmonicMeasure hU (hcont a ha) hlim
  have h2 := tendsto_levyProkhorovDist_euclideanHarmonicMeasure hU (hcont a ha) hlim'
  have h3 := h1.add h2
  rw [add_zero] at h3
  have hP := isProbabilityMeasure_euclideanHarmonicMeasure target hU
  have h4 : Tendsto (fun n => levyProkhorovDist (euclideanHarmonicMeasure target U (zs (φ n)))
      (euclideanHarmonicMeasure target U (zs' (φ n)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => ?_) h3
    have ht := levyProkhorovDist_triangle (euclideanHarmonicMeasure target U (zs (φ n)))
      (euclideanHarmonicMeasure target U a) (euclideanHarmonicMeasure target U (zs' (φ n)))
    rw [levyProkhorovDist_comm (euclideanHarmonicMeasure target U a)] at ht
    exact ht
  obtain ⟨n, hn⟩ := (h4.eventually (gt_mem_nhds hη)).exists
  exact (not_le.2 hn) (hge (φ n))

/-- **Translating a law.** If `dist v v' < r`, the images of a measure under the translations
by `v` and by `v'` are at Lévy–Prokhorov edistance at most `r`. -/
theorem levyProkhorovEDist_map_const_add_le (ν : Measure Plane) {v v' : Plane} {r : ℝ≥0}
    (hr : dist v v' < r) :
    levyProkhorovEDist (ν.map (fun x => v + x)) (ν.map (fun x => v' + x)) ≤ r := by
  refine LatticeProb.levyProkhorovEDist_map_le_of_bad ν (measurable_const_add v)
    (measurable_const_add v') r ?_
  have hempty : {x : Plane | (r : ℝ≥0∞) ≤ edist (v + x) (v' + x)} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    rw [edist_add_right, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
    exact hr
  rw [hempty, measure_empty]
  exact zero_le

/-- **Translating the domain and the base points.** The Lévy–Prokhorov edistance between the
harmonic measures of `∂(U + w)` seen from `z` and from `z'` is at most the one between the
harmonic measures of `∂U` seen from `z - w` and from `z' - w`. -/
theorem levyProkhorovEDist_euclideanHarmonicMeasure_sub_preimage_le
    (target : AnisotropicBrownianTarget) {U : Set Plane} (hU : IsOpen U) (w z z' : Plane) :
    levyProkhorovEDist (euclideanHarmonicMeasure target ((fun x : Plane => x - w) ⁻¹' U) z)
      (euclideanHarmonicMeasure target ((fun x : Plane => x - w) ⁻¹' U) z') ≤
    levyProkhorovEDist (euclideanHarmonicMeasure target U (z - w))
      (euclideanHarmonicMeasure target U (z' - w)) := by
  rw [euclideanHarmonicMeasure_sub_preimage target hU w z,
    euclideanHarmonicMeasure_sub_preimage target hU w z']
  refine LatticeProb.levyProkhorovEDist_map_le_of_lipschitz_one ?_ (measurable_const_add w) _ _
  exact LipschitzWith.of_dist_le_mul fun x y => by simp

end

end ReflectedGMS.GMS
