import LatticeProb.Walk.ReflectedGMS.GMS.ExitPointClock
import LatticeProb.Prob.ConvergenceInLawCriteria.ExtendedMappingAE
import LatticeProb.Prob.LevyProkhorovDistance.FiniteMeasureLevyProkhorov
import LatticeProb.Prob.HittingAndExitTimes.ConvergesWeaklyInCMapping

/-!
# Exit laws from translated domains under weak convergence

Ingredients of the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515) at
the starting point of Theorem 1.16, where the domain `|S_k|⁻¹ S_k^P` is a translate of a fixed
domain by an offset which depends on `k`:

* `tendsto_integral_comp_of_continuousAt_param`: the extended continuous mapping theorem
  (Billingsley, *Convergence of Probability Measures*, Theorem 5.5) for a family of maps
  `F a` depending on a parameter `a`, along a convergent sequence of parameters, when
  `(a, x) ↦ F a x` is jointly continuous at `(a, x)` for almost every `x` of the limit law;
* `exitPointFrom_sub_preimage`: exit points from a translated domain;
* `pathLaw_map_scaledBrownianPath`: Brownian scaling of the law of the Brownian target;
* `euclideanHarmonicMeasure_map_smul`, `euclideanHarmonicMeasure_sub_preimage`: harmonic
  measure under dilations and translations;
* `ExitPointContinuousAt`: almost every Brownian path is a point of joint continuity of the
  exit point map (in the start and the path);
* `tendsto_levyProkhorovDist_exitLaw_shift`: if path laws converge weakly to the law of the
  Brownian target and the offsets `vₙ` converge to `v`, the exit laws from the translates
  `U + vₙ` converge in the Lévy–Prokhorov metric to the harmonic measure of `U + v` seen
  from `0`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open ReflectedGMS.StatementIngredients

noncomputable section

section Mapping

variable {A E T : Type*} [TopologicalSpace A] [TopologicalSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

/-- **Extended continuous mapping theorem along a convergent sequence of parameters.** If the
laws `νs n` converge weakly to `ν`, the parameters `as n` converge to `a`, and the map
`(a, x) ↦ F a x` is jointly continuous at `(a, x)` for `ν`-almost every `x`, then the laws of
`F (as n)` under `νs n` converge weakly to the law of `F a` under `ν`. -/
theorem tendsto_integral_comp_of_continuousAt_param (F : A → E → T)
    (hF : ∀ a, Measurable (F a)) {a : A} {as : ℕ → A} (has : Tendsto as atTop (𝓝 a))
    (ν : Measure E) [IsProbabilityMeasure ν] (νs : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (νs n)]
    (hlim : ∀ G : E →ᵇ ℝ, Tendsto (fun n => ∫ x, G x ∂(νs n)) atTop (𝓝 (∫ x, G x ∂ν)))
    (hc : ∀ᵐ x ∂ν, ContinuousAt (fun q : A × E => F q.1 q.2) (a, x)) (G : T →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, G (F (as n) x) ∂(νs n)) atTop (𝓝 (∫ x, G (F a x) ∂ν)) := by
  let m : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hO : @OpensMeasurableSpace E m.toUniformSpace.toTopologicalSpace _ :=
    ‹OpensMeasurableSpace E›
  refine @LatticeProb.tendsto_integral_comp_of_ae_locally_uniform E T m _ _ hO _ _ ν _ νs _
    hlim (F a) (fun n => F (as n)) (fun n => hF (as n)) (hF a) ?_ G
  filter_upwards [hc] with x hx
  intro ε hε
  have hmem : (fun q : A × E => F q.1 q.2) ⁻¹' Metric.ball (F a x) ε ∈ 𝓝 (a, x) :=
    hx.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨δ, hδ, hball⟩ := (@Metric.mem_nhds_iff E m x V).1 hV
  obtain ⟨N, hN⟩ := eventually_atTop.1 (has.eventually_mem hU)
  exact ⟨δ, hδ, N, fun n hn y hy => (Metric.mem_ball.1 (Set.mem_preimage.1
    (hUV (Set.mk_mem_prod (hN n hn) (hball (show y ∈ @Metric.ball E m x δ from hy)))))).le⟩

end Mapping

/-- **Exit points from a translated domain.** The path `z + ω` leaves `U + v` at `v` plus the
point where `(z - v) + ω` leaves `U`. -/
theorem exitPointFrom_sub_preimage (U : Set Plane) (v z : Plane)
    (ω : BouRabeeGwynne.BrownianPath 2) :
    exitPointFrom ((fun x : Plane => x - v) ⁻¹' U) z ω = v + exitPointFrom U (z - v) ω := by
  have hτ : BouRabeeGwynne.continuousExitTime ((fun x : Plane => x - v) ⁻¹' U) z ω =
      BouRabeeGwynne.continuousExitTime U (z - v) ω :=
    continuousExitTime_congr fun t => by
      change z + ω t - v ∈ U ↔ z - v + ω t ∈ U
      rw [add_sub_right_comm]
  unfold exitPointFrom
  rw [hτ]
  abel

/-- A linear image of a path commutes with Brownian scaling. -/
theorem scaledBrownianPath_linearImageBrownianPath (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ≥0)
    (ω : BouRabeeGwynne.BrownianPath 2) :
    BouRabeeGwynne.scaledBrownianPath r (linearImageBrownianPath M ω) =
      linearImageBrownianPath M (BouRabeeGwynne.scaledBrownianPath r ω) := by
  ext t i
  simp only [BouRabeeGwynne.scaledBrownianPath_apply, PiLp.smul_apply,
    linearImageBrownianPath_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Brownian scaling** of the law of the Brownian target: for `r > 0` the law of
`t ↦ r⁻¹ B(r² t)` is the law of `B`. -/
theorem pathLaw_map_scaledBrownianPath (target : AnisotropicBrownianTarget) {r : ℝ≥0}
    (hr : 0 < r) :
    (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)).map
      (BouRabeeGwynne.scaledBrownianPath r) = target.pathLaw := by
  have hA := measurable_linearImageBrownianPath target.factor
  have hS := BouRabeeGwynne.measurable_scaledBrownianPath (d := 2) r
  simp only [AnisotropicBrownianTarget.pathLaw, anisotropicBrownianLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hS hA]
  have hcomm : BouRabeeGwynne.scaledBrownianPath r ∘ linearImageBrownianPath target.factor =
      linearImageBrownianPath target.factor ∘ BouRabeeGwynne.scaledBrownianPath r :=
    funext fun ω => scaledBrownianPath_linearImageBrownianPath target.factor r ω
  rw [hcomm, ← Measure.map_map hA hS,
    BouRabeeGwynne.standardBrownianLaw_map_scale target.isStandard hr]

/-- **Harmonic measure under dilations.** For `c > 0`, the image under `x ↦ c x` of the
harmonic measure of `∂U` seen from `z` is the harmonic measure of `∂(c U)` seen from `c z`. -/
theorem euclideanHarmonicMeasure_map_smul (target : AnisotropicBrownianTarget) {U : Set Plane}
    (hU : IsOpen U) (z : Plane) {c : ℝ≥0} (hc : 0 < c) :
    (euclideanHarmonicMeasure target U z).map (fun x => (c : ℝ) • x) =
      euclideanHarmonicMeasure target ((fun x : Plane => (c : ℝ)⁻¹ • x) ⁻¹' U)
        ((c : ℝ) • z) := by
  have hc' : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc).ne'
  have hU' : IsOpen ((fun x : Plane => (c : ℝ)⁻¹ • x) ⁻¹' U) :=
    hU.preimage (continuous_const_smul _)
  have hr : (0 : ℝ≥0) < c⁻¹ := inv_pos.mpr hc
  have hpt : ∀ ω : BouRabeeGwynne.BrownianPath 2,
      exitPointFrom ((fun x : Plane => (c : ℝ)⁻¹ • x) ⁻¹' U) ((c : ℝ) • z)
          (BouRabeeGwynne.scaledBrownianPath c⁻¹ ω) =
        (c : ℝ) • exitPointFrom U z ω := by
    intro ω
    rw [← exitPointFrom_smul hc' U z ω]
    refine exitPointFrom_eq_of_orderIso (OrderIso.mulLeft₀ (c⁻¹ ^ 2) (pow_pos hr 2)) ?_
    intro t
    rw [BouRabeeGwynne.scaledBrownianPath_apply, ContinuousMap.smul_apply,
      OrderIso.mulLeft₀_apply, NNReal.coe_inv, inv_inv]
  unfold euclideanHarmonicMeasure
  rw [Measure.map_map (continuous_const_smul (c : ℝ)).measurable
    (measurable_exitPointFrom_path hU z),
    ← pathLaw_map_scaledBrownianPath target hr,
    Measure.map_map (measurable_exitPointFrom_path hU' _)
      (BouRabeeGwynne.measurable_scaledBrownianPath c⁻¹),
    pathLaw_map_scaledBrownianPath target hr]
  congr 1
  funext ω
  exact (hpt ω).symm

/-- **Harmonic measure under translations.** The harmonic measure of `∂(U + v)` seen from `z`
is the image under `x ↦ v + x` of the harmonic measure of `∂U` seen from `z - v`. -/
theorem euclideanHarmonicMeasure_sub_preimage (target : AnisotropicBrownianTarget)
    {U : Set Plane} (hU : IsOpen U) (v z : Plane) :
    euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) z =
      (euclideanHarmonicMeasure target U (z - v)).map (fun x => v + x) := by
  unfold euclideanHarmonicMeasure
  rw [Measure.map_map (continuous_const_add v).measurable
    (measurable_exitPointFrom_path hU (z - v))]
  congr 1
  funext ω
  exact exitPointFrom_sub_preimage U v z ω

/-- **Joint continuity of the exit point at almost every Brownian path.** For almost every
path `ω` of the Brownian target, the map `(x, f) ↦ exitPointFrom U x f` is continuous at
`(z, ω)`. -/
def ExitPointContinuousAt (target : AnisotropicBrownianTarget) (U : Set Plane) (z : Plane) :
    Prop :=
  ∀ᵐ ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)),
    ContinuousAt (fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2)
      (z, ω)

/-- **Joint continuity of exit points from moving translates.** If almost every Brownian path is
a point of joint continuity of the exit point from `U` at the start `-v`, then almost every
Brownian path `ω` is a point of continuity at `(v, ω)` of the map sending `(w, f)` to the point
where `f` started at `0` leaves the translate `U + w`. -/
theorem ae_continuousAt_exitPointFrom_sub_preimage {target : AnisotropicBrownianTarget}
    {U : Set Plane} {v : Plane} (hcont : ExitPointContinuousAt target U (-v)) :
    ∀ᵐ ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)),
      ContinuousAt (fun q : Plane × BouRabeeGwynne.BrownianPath 2 =>
        exitPointFrom ((fun x : Plane => x - q.1) ⁻¹' U) 0 q.2) (v, ω) := by
  filter_upwards [hcont] with ω hω
  have hg : ContinuousAt
      (fun q : Plane × BouRabeeGwynne.BrownianPath 2 => ((0 : Plane) - q.1, q.2)) (v, ω) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousAt
  have h1 := ContinuousAt.comp_of_eq
    (g := fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2)
    (f := fun q : Plane × BouRabeeGwynne.BrownianPath 2 => ((0 : Plane) - q.1, q.2))
    hω hg (by simp)
  have h2 := ContinuousAt.add (f := fun q : Plane × BouRabeeGwynne.BrownianPath 2 => q.1)
    (g := (fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2) ∘
      fun q : Plane × BouRabeeGwynne.BrownianPath 2 => ((0 : Plane) - q.1, q.2))
    continuousAt_fst h1
  have hFeq : (fun q : Plane × BouRabeeGwynne.BrownianPath 2 =>
        exitPointFrom ((fun x : Plane => x - q.1) ⁻¹' U) 0 q.2) =
      fun q => q.1 + ((fun x : Plane × BouRabeeGwynne.BrownianPath 2 => exitPointFrom U x.1 x.2) ∘
        fun q : Plane × BouRabeeGwynne.BrownianPath 2 => ((0 : Plane) - q.1, q.2)) q :=
    funext fun q => exitPointFrom_sub_preimage U q.1 0 q.2
  rw [hFeq]
  exact h2

/-- **Exit laws from converging translates, against bounded continuous test functions.** Let
the path laws `νs n` converge weakly to the law of the Brownian target, let `vs n → v`, and let
almost every Brownian path be a point of joint continuity of the exit point from `U` at the
start `-v`. Then for every bounded continuous `G`, the integral of `G` against the law under
`νs n` of the point where the path leaves `U + vs n` converges to its integral against the
harmonic measure of `∂(U + v)` seen from `0`. -/
theorem tendsto_integral_exitLaw_shift {target : AnisotropicBrownianTarget}
    {U : Set Plane} (hU : IsOpen U) {v : Plane} {vs : ℕ → Plane}
    (hv : Tendsto vs atTop (𝓝 v)) (hcont : ExitPointContinuousAt target U (-v))
    (νs : ℕ → Measure (BouRabeeGwynne.BrownianPath 2)) [∀ n, IsProbabilityMeasure (νs n)]
    (hlim : ∀ G : BouRabeeGwynne.BrownianPath 2 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G ω ∂(νs n)) atTop
        (𝓝 (∫ ω, G ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)))))
    (G : Plane →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, G x
        ∂((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0))) atTop
      (𝓝 (∫ x, G x ∂(euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0))) := by
  have hFm : ∀ w : Plane, Measurable (exitPointFrom ((fun x : Plane => x - w) ⁻¹' U) 0) :=
    fun w => measurable_exitPointFrom_path (hU.preimage (continuous_sub_right w)) 0
  have key := tendsto_integral_comp_of_continuousAt_param
    (fun w : Plane => exitPointFrom ((fun x : Plane => x - w) ⁻¹' U) 0) hFm hv
    (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) νs hlim
    (ae_continuousAt_exitPointFrom_sub_preimage hcont) G
  have h0 : ∫ x, G x ∂(euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0) =
      ∫ ω, G (exitPointFrom ((fun x : Plane => x - v) ⁻¹' U) 0 ω)
        ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) :=
    integral_map (hFm v).aemeasurable G.continuous.measurable.aestronglyMeasurable
  have hn : ∀ n, ∫ ω, G (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0 ω) ∂(νs n) =
      ∫ x, G x ∂((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0)) := fun n =>
    (integral_map (hFm (vs n)).aemeasurable G.continuous.measurable.aestronglyMeasurable).symm
  rw [h0]
  exact key.congr hn

/-- **Exit laws from converging translates.** Let the path laws `νs n` converge weakly to the
law of the Brownian target, let `vs n → v`, and let almost every Brownian path be a point of
joint continuity of the exit point from `U` at the start `-v`. Then the law under `νs n` of
the point where the path leaves `U + vs n` converges, in the Lévy–Prokhorov metric, to the
harmonic measure of `∂(U + v)` seen from `0`. -/
theorem tendsto_levyProkhorovDist_exitLaw_shift {target : AnisotropicBrownianTarget}
    {U : Set Plane} (hU : IsOpen U) {v : Plane} {vs : ℕ → Plane}
    (hv : Tendsto vs atTop (𝓝 v)) (hcont : ExitPointContinuousAt target U (-v))
    (νs : ℕ → Measure (BouRabeeGwynne.BrownianPath 2)) [∀ n, IsProbabilityMeasure (νs n)]
    (hlim : ∀ G : BouRabeeGwynne.BrownianPath 2 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G ω ∂(νs n)) atTop
        (𝓝 (∫ ω, G ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))))) :
    Tendsto (fun n => levyProkhorovDist
      ((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0))
      (euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0)) atTop (𝓝 0) := by
  have hFm : ∀ w : Plane, Measurable (exitPointFrom ((fun x : Plane => x - w) ⁻¹' U) 0) :=
    fun w => measurable_exitPointFrom_path (hU.preimage (continuous_sub_right w)) 0
  have hP : ∀ n, IsProbabilityMeasure
      ((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hFm (vs n)).aemeasurable).2 inferInstance
  have hP0 : IsProbabilityMeasure (euclideanHarmonicMeasure target
      ((fun x : Plane => x - v) ⁻¹' U) 0) :=
    (Measure.isProbabilityMeasure_map_iff (hFm v).aemeasurable).2 inferInstance
  let Ps : ℕ → ProbabilityMeasure Plane := fun n => ⟨_, hP n⟩
  let P : ProbabilityMeasure Plane := ⟨_, hP0⟩
  have hT : Tendsto Ps atTop (𝓝 P) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro G
    simp only [Ps, P, ProbabilityMeasure.coe_mk]
    exact tendsto_integral_exitLaw_shift hU hv hcont νs hlim G
  have hfin := LatticeProb.tendsto_levyProkhorovDist_of_tendsto_probabilityMeasure hT
  simpa only [Ps, P, ProbabilityMeasure.coe_mk] using hfin

end

end ReflectedGMS.GMS
