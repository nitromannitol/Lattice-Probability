import LatticeProb.Bonanno.ReflectedGMS.GMS.OriginExitLaw

/-!
# Exit laws from translates with offsets in a compact set

Ingredients of the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515) at
the starting point of Theorem 1.16. After scaling by `|S_k|⁻¹`, the parent block `S_k^P` of the
square `S_k` around the origin is a translate `U + w_k` of a fixed open square `U`, by an offset
`w_k` which ranges over a compact set. The results below compare the exit law of the walk with
the Euclidean harmonic measure seen from the starting point, uniformly in such offsets.

* `tendsto_levyProkhorovDist_exitLaw_harmonic_shift`: if path laws `νs n` converge weakly to the
  law of the Brownian target and `vs n → v`, the Lévy–Prokhorov distance between the law of the
  exit point from `U + vs n` under `νs n` and the harmonic measure of `∂(U + vs n)` seen from `0`
  tends to `0`;
* `tendsto_levyProkhorovDist_exitLaw_harmonic_of_isCompact`: the same for arbitrary offsets in a
  compact set `W` (by extraction of convergent subsequences);
* `tendsto_levyProkhorovDist_walkExitLaw_of_isCompact`: for the walk of Theorem 1.16, the exit law
  of `Ŷ` from the dilate `ε⁻¹ (U + w)` and the harmonic measure of its boundary seen from `0`,
  both scaled by `ε`, are close when `ε` is small, uniformly in `w ∈ W`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open ReflectedGMS.StatementIngredients

noncomputable section

/-- **Exit laws and harmonic measures of converging translates.** Let the path laws `νs n`
converge weakly to the law of the Brownian target, let `vs n → v`, and let almost every Brownian
path be a point of joint continuity of the exit point from `U` at the start `-v`. Then the
Lévy–Prokhorov distance between the law under `νs n` of the point where the path leaves
`U + vs n` and the harmonic measure of `∂(U + vs n)` seen from `0` tends to `0`. -/
theorem tendsto_levyProkhorovDist_exitLaw_harmonic_shift {target : AnisotropicBrownianTarget}
    {U : Set Plane} (hU : IsOpen U) {v : Plane} {vs : ℕ → Plane}
    (hv : Tendsto vs atTop (𝓝 v)) (hcont : ExitPointContinuousAt target U (-v))
    (νs : ℕ → Measure (BouRabeeGwynne.BrownianPath 2)) [∀ n, IsProbabilityMeasure (νs n)]
    (hlim : ∀ G : BouRabeeGwynne.BrownianPath 2 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G ω ∂(νs n)) atTop
        (𝓝 (∫ ω, G ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))))) :
    Tendsto (fun n => levyProkhorovDist
      ((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0))
      (euclideanHarmonicMeasure target ((fun x : Plane => x - vs n) ⁻¹' U) 0)) atTop (𝓝 0) := by
  have hFm : ∀ w : Plane, Measurable (exitPointFrom ((fun x : Plane => x - w) ⁻¹' U) 0) :=
    fun w => measurable_exitPointFrom_path (hU.preimage (continuous_sub_right w)) 0
  have h1 := tendsto_levyProkhorovDist_exitLaw_shift hU hv hcont νs hlim
  have h2 : Tendsto (fun n => levyProkhorovDist
      (euclideanHarmonicMeasure target ((fun x : Plane => x - vs n) ⁻¹' U) 0)
      (euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0)) atTop (𝓝 0) :=
    tendsto_levyProkhorovDist_exitLaw_shift hU hv hcont
      (fun _ => (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)))
      (fun _ => tendsto_const_nhds)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => ?_) h3
  have hA : IsProbabilityMeasure
      ((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hFm (vs n)).aemeasurable).2 inferInstance
  have hB : IsProbabilityMeasure
      (euclideanHarmonicMeasure target ((fun x : Plane => x - vs n) ⁻¹' U) 0) :=
    (Measure.isProbabilityMeasure_map_iff (hFm (vs n)).aemeasurable).2 inferInstance
  have hC : IsProbabilityMeasure
      (euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0) :=
    (Measure.isProbabilityMeasure_map_iff (hFm v).aemeasurable).2 inferInstance
  have ht := levyProkhorovDist_triangle
    ((νs n).map (exitPointFrom ((fun x : Plane => x - vs n) ⁻¹' U) 0))
    (euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0)
    (euclideanHarmonicMeasure target ((fun x : Plane => x - vs n) ⁻¹' U) 0)
  rw [levyProkhorovDist_comm
    (euclideanHarmonicMeasure target ((fun x : Plane => x - v) ⁻¹' U) 0)] at ht
  exact ht

/-- **Exit laws from translates with offsets in a compact set.** Let the path laws `νs n`
converge weakly to the law of the Brownian target, let the offsets `ws n` lie in a compact set
`W`, and let almost every Brownian path be a point of joint continuity of the exit point from `U`
at every start `-w`, `w ∈ W`. Then the Lévy–Prokhorov distance between the law under `νs n` of
the point where the path leaves `U + ws n` and the harmonic measure of `∂(U + ws n)` seen from
`0` tends to `0`. -/
theorem tendsto_levyProkhorovDist_exitLaw_harmonic_of_isCompact
    {target : AnisotropicBrownianTarget} {U : Set Plane} (hU : IsOpen U) {W : Set Plane}
    (hW : IsCompact W) (hcont : ∀ w ∈ W, ExitPointContinuousAt target U (-w))
    {ws : ℕ → Plane} (hws : ∀ n, ws n ∈ W)
    (νs : ℕ → Measure (BouRabeeGwynne.BrownianPath 2)) [∀ n, IsProbabilityMeasure (νs n)]
    (hlim : ∀ G : BouRabeeGwynne.BrownianPath 2 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G ω ∂(νs n)) atTop
        (𝓝 (∫ ω, G ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2))))) :
    Tendsto (fun n => levyProkhorovDist
      ((νs n).map (exitPointFrom ((fun x : Plane => x - ws n) ⁻¹' U) 0))
      (euclideanHarmonicMeasure target ((fun x : Plane => x - ws n) ⁻¹' U) 0)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, ha, φ, hφ, hlimφ⟩ := hW.tendsto_subseq fun n => hws (ns n)
  refine ⟨φ, ?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  exact tendsto_levyProkhorovDist_exitLaw_harmonic_shift hU hlimφ (hcont a ha)
    (fun n => νs (ns (φ n))) fun G => (hlim G).comp hnsφ

/-- **Exit laws of the walk from dilated translates, uniformly in compact offsets.** Let `H` be
a recurrent configuration with positive holding times, `Q` the law of the jump chain of the
simple random walk started from `K₀`, and assume the convergence of Theorem 1.16 for the walk
`Ŷ` with points `p`. Let `es n → 0` be positive scales, and let the offsets `ws n` lie in a
compact set `W` such that almost every Brownian path is a point of joint continuity of the exit
point from `U` at every start `-w`, `w ∈ W`. Then, for the open sets
`U_n = es n⁻¹ (U + ws n)`, the Lévy–Prokhorov distance between the exit law of `Ŷ` from `U_n`
and the harmonic measure of `∂U_n` seen from `0`, both scaled by `es n`, tends to `0`. -/
theorem tendsto_levyProkhorovDist_walkExitLaw_of_isCompact {H : CellConfig} [Countable H.cells]
    (hrec : H.Recurrent) (hpos : ∀ K, 0 < H.holding K) {K₀ : H.cells}
    {Q : Measure (ℕ → H.cells)} (hQ : H.IsSRWLaw K₀ Q) (p : H.cells → Plane)
    {target : AnisotropicBrownianTarget}
    (hconv : ConvergesWeaklyInC Q (H.interpolatedWalk p) target)
    {U : Set Plane} (hU : IsOpen U) {W : Set Plane} (hW : IsCompact W)
    (hcont : ∀ w ∈ W, ExitPointContinuousAt target U (-w))
    {es : ℕ → ℝ≥0} (hes : ∀ n, 0 < es n) (hes0 : Tendsto es atTop (𝓝 0))
    {ws : ℕ → Plane} (hws : ∀ n, ws n ∈ W) :
    Tendsto (fun n => levyProkhorovDist
      ((H.walkExitLaw p ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) Q).map
        fun x => (es n : ℝ) • x)
      ((euclideanHarmonicMeasure target ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) 0).map
        fun x => (es n : ℝ) • x)) atTop (𝓝 0) := by
  have hQP := hQ.1
  have hY : ∀ n, AEMeasurable (H.interpolatedWalk p (es n)) Q := fun n =>
    LatticeProb.CellConfigWalk.aemeasurable_interpolatedWalk_of_recurrent hrec hpos hQ p (es n)
  have hνP : ∀ n, IsProbabilityMeasure (Q.map (H.interpolatedWalk p (es n))) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hY n)).2 hQP
  have hFm : ∀ w : Plane, Measurable (exitPointFrom ((fun x : Plane => x - w) ⁻¹' U) 0) :=
    fun w => measurable_exitPointFrom_path (hU.preimage (continuous_sub_right w)) 0
  have hesW : Tendsto es atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hes0, Eventually.of_forall hes⟩
  have hlim : ∀ G : BouRabeeGwynne.BrownianPath 2 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G ω ∂(Q.map (H.interpolatedWalk p (es n)))) atTop
        (𝓝 (∫ ω, G ω ∂(target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)))) := by
    intro G
    have hG := hconv G G.continuous ⟨‖G‖, fun x => by
      rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm x⟩
    refine Tendsto.congr (fun n => ?_) (hG.comp hesW)
    exact (integral_map (hY n) G.continuous.measurable.aestronglyMeasurable).symm
  refine (tendsto_levyProkhorovDist_exitLaw_harmonic_of_isCompact hU hW hcont hws
    (fun n => Q.map (H.interpolatedWalk p (es n))) hlim).congr fun n => ?_
  have hε' : (es n : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hes n)).ne'
  have hUn : IsOpen ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) :=
    hU.preimage ((continuous_const_smul _).sub continuous_const)
  have hset : (fun x : Plane => (es n : ℝ)⁻¹ • x) ⁻¹'
      ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) = (fun x : Plane => x - ws n) ⁻¹' U := by
    ext x
    simp only [mem_preimage, smul_inv_smul₀ hε']
  have hA : (Q.map (H.interpolatedWalk p (es n))).map
        (exitPointFrom ((fun x : Plane => x - ws n) ⁻¹' U) 0) =
      (H.walkExitLaw p ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) Q).map
        fun x => (es n : ℝ) • x := by
    rw [CellConfig.map_walkExitLaw_smul hrec hpos hQ p (hes n) hUn, hset]
    exact AEMeasurable.map_map_of_aemeasurable (hFm (ws n)).aemeasurable (hY n)
  have hB : euclideanHarmonicMeasure target ((fun x : Plane => x - ws n) ⁻¹' U) 0 =
      (euclideanHarmonicMeasure target ((fun x : Plane => (es n : ℝ) • x - ws n) ⁻¹' U) 0).map
        fun x => (es n : ℝ) • x := by
    rw [euclideanHarmonicMeasure_map_smul target hUn 0 (hes n), hset, smul_zero]
  exact congrArg₂ levyProkhorovDist hA hB

end

end ReflectedGMS.GMS
