import LatticeProb.Walk.ReflectedGMS.GMS.WalkTailCoupling
import LatticeProb.Walk.ReflectedGMS.GMS.PathCurveLevyProkhorov
import LatticeProb.Topology.UnboundedRayCurveClasses.UnboundedRayProjection
import LatticeProb.Topology.UnboundedRayCurveClasses.UnboundedRayCurveLaw
import LatticeProb.Topology.PolishContinuousMap
import LatticeProb.Prob.LevyProkhorovDistance.LevyProkhorovIsometricEmbedding
import LatticeProb.Prob.HittingAndExitTimes.ContinuousMapUnboundedRange

/-!
# Curve laws near translated Brownian curve laws

Paths carry the local uniform metric `dUnif` (whose topology is the compact-open topology) and
curves modulo time parametrization the local curve distance (1.8) of GMS (arXiv:1807.07515). Fix a
probability law `μ₀` on paths with unbounded range (in the application, Brownian motion with the
covariance of Theorem 1.16) and a compact set `C` of starting points. For every `θ > 0` there is
`δ > 0` such that every law `μ` on unbounded paths within `δ` of the translate of `μ₀` by some
`c ∈ C` in the Lévy–Prokhorov distance for `dUnif` has its curve law within `2θ` of the curve law
of that translate. This is the step "Tightness of the tails and continuity of the Brownian limit
give locally uniform convergence in law of the reparametrized paths ... Bounded convergence in
(1.8) then gives the curve convergence modulo time" of the written proof of the uniform-start step
of GMS Theorem 3.10 ("Uniform starting points for the GMS invariance principle"), in quantitative
form, uniformly over the starting points in `C`.

## Main results

* `unboundedCurveLaw_eq_curveLaw`, `brownianCurveLaw_eq_unboundedCurveLaw`: the Brownian curve law
  of Theorem 3.10 is the curve law of the translated Brownian path law.
* `levyProkhorovEDist_map_translatePath`: spatial translation preserves the Lévy–Prokhorov distance
  of path laws.
* `exists_pos_levyProkhorovEDist_unboundedCurveLaw_translate_le`,
  `exists_pos_levyProkhorovEDist_unboundedCurveLaw_brownianCurveLaw_le`: the uniform bound.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open StatementIngredients

noncomputable section

local instance translatedCurveMeasurableSpace :
    MeasurableSpace (UnboundedRayCurveSpace 2) := borel _
local instance translatedCurveBorelSpace : BorelSpace (UnboundedRayCurveSpace 2) := ⟨rfl⟩
attribute [local instance] dUnifMetricSpace

/-- The curve law of a probability law on paths with unbounded range is the projected law of its
supported lift. -/
theorem unboundedCurveLaw_eq_curveLaw (μ : Measure (Path 2)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ f : Path 2 ∂μ, ¬ Bornology.IsBounded (Set.range f)) :
    unboundedCurveLaw μ = curveLaw μ hμ := by
  have e : MeasurableEmbedding (Subtype.val : UnboundedRay 2 → Path 2) :=
    MeasurableEmbedding.subtype_coe (measurableSet_continuousMap_unbounded_range 0)
  have hlift : (μ.comap (Subtype.val : UnboundedRay 2 → Path 2)).map Subtype.val = μ := by
    rw [e.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  exact map_project_eq_curveLaw μ hμ _ hlift

/-- The Brownian curve law of Theorem 3.10 started from `z` is the curve law of the Brownian path
law translated by `z`. -/
theorem brownianCurveLaw_eq_unboundedCurveLaw (target : AnisotropicBrownianTarget) (z : Plane) :
    brownianCurveLaw target z =
      unboundedCurveLaw ((target.pathLaw : Measure (Path 2)).map (translatePath z)) := by
  have hsupport : ∀ᵐ f : Path 2 ∂((target.pathLaw : Measure (Path 2)).map (translatePath z)),
      ¬ Bornology.IsBounded (Set.range f) := by
    apply (ae_map_iff (continuous_translatePath z).measurable.aemeasurable
      (measurableSet_continuousMap_unbounded_range 0)).2
    filter_upwards [ae_unbounded_range_anisotropicBrownian target] with f hf
    exact unbounded_range_translatePath z f hf
  have : IsProbabilityMeasure ((target.pathLaw : Measure (Path 2)).map (translatePath z)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_translatePath z).measurable.aemeasurable).2 inferInstance
  rw [unboundedCurveLaw_eq_curveLaw _ hsupport]
  rfl

/-- Spatial translation is an isometry of the local uniform metric `dUnif`. -/
theorem isometry_translatePath (c : Plane) : Isometry (translatePath (d := 2) c) := by
  apply Isometry.of_dist_eq
  intro f g
  change dUnif (translatePath c f) (translatePath c g) = dUnif f g
  have h : ∀ T : ℝ≥0, pathSupDist T (translatePath c f) (translatePath c g) =
      pathSupDist T f g := by
    intro T
    unfold pathSupDist
    congr 1
    funext t
    exact dist_add_left c (f t.1) (g t.1)
  unfold dUnif dUnifIntegrand
  simp only [h]

/-- Spatial translation is a measurable embedding of the path space. -/
theorem measurableEmbedding_translatePath (c : Plane) :
    MeasurableEmbedding (translatePath (d := 2) c) := by
  let e : Path 2 ≃ᵐ Path 2 :=
    { toFun := translatePath c
      invFun := translatePath (-c)
      left_inv := fun f => by
        ext t
        simp [translatePath]
      right_inv := fun f => by
        ext t
        simp [translatePath]
      measurable_toFun := (continuous_translatePath c).measurable
      measurable_invFun := (continuous_translatePath (-c)).measurable }
  exact e.measurableEmbedding

/-- Spatial translation preserves the Lévy–Prokhorov distance of path laws for `dUnif`. -/
theorem levyProkhorovEDist_map_translatePath (c : Plane) (μ ν : Measure (Path 2)) :
    levyProkhorovEDist (μ.map (translatePath c)) (ν.map (translatePath c)) =
      levyProkhorovEDist μ ν :=
  levyProkhorovEDist_map_eq_of_isometry (isometry_translatePath c)
    (measurableEmbedding_translatePath c) μ ν

/-- **Curve laws near translates of a fixed law, uniformly over a compact set of translations.**
Let `μ₀` be a probability law on continuous paths with unbounded range and `C` a compact set of
points. For every `θ > 0` there is `δ > 0` such that for every `c ∈ C` and every law `μ` on paths
with unbounded range within `δ` of the translate of `μ₀` by `c` in the Lévy–Prokhorov distance for
`dUnif`, the curve laws modulo time parametrization of `μ` and of that translate are within `2θ`.

The translates of a compact set of unbounded paths carrying mass `1 - θ` under `μ₀` form a compact
set of unbounded paths carrying mass `1 - θ` under every translate, and the projection to curves is
uniformly continuous at its points. -/
theorem exists_pos_levyProkhorovEDist_unboundedCurveLaw_translate_le
    (μ₀ : Measure (Path 2)) [IsProbabilityMeasure μ₀]
    (hμ₀ : ∀ᵐ f : Path 2 ∂μ₀, ¬ Bornology.IsBounded (Set.range f))
    {C : Set Plane} (hC : IsCompact C) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c ∈ C, ∀ μ : Measure (Path 2),
      (∀ᵐ f : Path 2 ∂μ, ¬ Bornology.IsBounded (Set.range f)) →
      levyProkhorovEDist μ (μ₀.map (translatePath c)) < δ →
      levyProkhorovEDist (unboundedCurveLaw μ) (unboundedCurveLaw (μ₀.map (translatePath c))) ≤
        2 * (θ : ℝ≥0∞) := by
  have : PolishSpace (Path 2) := polishSpace_continuousMap ℝ≥0 (EuclideanSpace ℝ (Fin 2))
  have hU : MeasurableSet unboundedPathSet := measurableSet_continuousMap_unbounded_range 0
  have hμ₀U : μ₀ unboundedPathSetᶜ = 0 := by
    rw [Set.compl_def]
    exact ae_iff.mp hμ₀
  obtain ⟨K₀, hK₀U, hK₀, hK₀μ⟩ :=
    hU.exists_isCompact_sdiff_lt (measure_ne_top μ₀ _) (ENNReal.coe_ne_zero.2 hθ.ne')
  have hK₀c : μ₀ K₀ᶜ ≤ θ := by
    calc μ₀ K₀ᶜ ≤ μ₀ (unboundedPathSetᶜ ∪ (unboundedPathSet \ K₀)) := by
          apply measure_mono
          intro f hf
          by_cases hfU : f ∈ unboundedPathSet
          · exact Or.inr ⟨hfU, hf⟩
          · exact Or.inl hfU
      _ ≤ μ₀ unboundedPathSetᶜ + μ₀ (unboundedPathSet \ K₀) := measure_union_le _ _
      _ ≤ θ := by
          rw [hμ₀U, zero_add]
          exact hK₀μ.le
  have hT : Continuous (fun p : Plane × Path 2 => translatePath p.1 p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Plane × Path 2) × ℝ≥0 => p.1.1 + p.1.2 p.2)
    fun_prop
  obtain ⟨KC, hKCdef⟩ : ∃ KC : Set (Path 2),
      KC = (fun p : Plane × Path 2 => translatePath p.1 p.2) '' (C ×ˢ K₀) := ⟨_, rfl⟩
  have hKC : IsCompact KC := by
    rw [hKCdef]
    exact (hC.prod hK₀).image hT
  have hKCU : KC ⊆ unboundedPathSet := by
    rw [hKCdef]
    rintro _ ⟨⟨c, f⟩, ⟨-, hf⟩, rfl⟩
    exact unbounded_range_translatePath c f (hK₀U hf)
  have hKS : IsCompact ((Subtype.val : unboundedPathSet → Path 2) ⁻¹' KC) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hKCU]
    exact hKC
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_edist_lt_of_isCompact
    (F := fun f : unboundedPathSet => project (⟨f.1, f.2⟩ : UnboundedRay 2))
    (continuous_project.comp (continuous_subtype_val.subtype_mk _)) hKS hθ
  refine ⟨min δ θ, lt_min hδ0 hθ, fun c hc μ hμ hμν => ?_⟩
  have hμS : μ unboundedPathSetᶜ = 0 := by
    rw [Set.compl_def]
    exact ae_iff.mp hμ
  have hνS : (μ₀.map (translatePath c)) unboundedPathSetᶜ = 0 := by
    rw [Measure.map_apply (continuous_translatePath c).measurable hU.compl]
    apply measure_mono_null _ hμ₀U
    intro f hf
    rw [Set.mem_preimage, Set.mem_compl_iff] at hf
    rw [Set.mem_compl_iff]
    exact fun hfU => hf (unbounded_range_translatePath c f hfU)
  have hνK : (μ₀.map (translatePath c))
      (Subtype.val '' ((Subtype.val : unboundedPathSet → Path 2) ⁻¹' KC))ᶜ ≤ θ := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hKCU,
      Measure.map_apply (continuous_translatePath c).measurable hKC.isClosed.measurableSet.compl]
    refine le_trans (measure_mono ?_) hK₀c
    intro f hf
    rw [Set.mem_preimage, Set.mem_compl_iff] at hf
    rw [Set.mem_compl_iff]
    refine fun hfK => hf ?_
    rw [hKCdef]
    exact ⟨(c, f), ⟨hc, hfK⟩, rfl⟩
  have hmain := levyProkhorovEDist_map_comap_le_of_isCompact hU
    (F := fun f : unboundedPathSet => project (⟨f.1, f.2⟩ : UnboundedRay 2))
    (continuous_project.comp (continuous_subtype_val.subtype_mk _)) hKS (θ := θ)
    (δ := min δ θ)
    (fun x hx y hxy => hδ x hx y (lt_of_lt_of_le hxy (ENNReal.coe_le_coe.2 (min_le_left δ θ))))
    hμS hνS hνK hμν
  calc levyProkhorovEDist (unboundedCurveLaw μ) (unboundedCurveLaw (μ₀.map (translatePath c)))
      ≤ ((θ + min δ θ : ℝ≥0) : ℝ≥0∞) := hmain
    _ ≤ 2 * (θ : ℝ≥0∞) := by
      rw [two_mul, ENNReal.coe_add]
      exact add_le_add le_rfl (ENNReal.coe_le_coe.2 (min_le_right δ θ))

/-- **Curve laws near the Brownian curve laws of Theorem 3.10, uniformly over a compact set of
starting points.** For every `θ > 0` there is `δ > 0` such that for every `c ∈ C` and every law
`μ` on paths with unbounded range within `δ` of Brownian motion with the covariance of `target`
started from `c` in the Lévy–Prokhorov distance for `dUnif`, the curve law of `μ` is within `2θ` of
`brownianCurveLaw target c`. -/
theorem exists_pos_levyProkhorovEDist_unboundedCurveLaw_brownianCurveLaw_le
    (target : AnisotropicBrownianTarget) {C : Set Plane} (hC : IsCompact C) {θ : ℝ≥0}
    (hθ : 0 < θ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c ∈ C, ∀ μ : Measure (Path 2),
      (∀ᵐ f : Path 2 ∂μ, ¬ Bornology.IsBounded (Set.range f)) →
      levyProkhorovEDist μ ((target.pathLaw : Measure (Path 2)).map (translatePath c)) < δ →
      levyProkhorovEDist (unboundedCurveLaw μ) (brownianCurveLaw target c) ≤
        2 * (θ : ℝ≥0∞) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_levyProkhorovEDist_unboundedCurveLaw_translate_le
    (target.pathLaw : Measure (Path 2)) (ae_unbounded_range_anisotropicBrownian target) hC hθ
  refine ⟨δ, hδ0, fun c hc μ hμ hμν => ?_⟩
  rw [brownianCurveLaw_eq_unboundedCurveLaw]
  exact hδ c hc μ hμ hμν

end

end ReflectedGMS.GMS
