/- Adapted from Leonardo Bonanno's lean-formalizations
   (https://github.com/leobon12/lean-formalizations), QuantumZipper.Proofs.RS
   modules GenerationBasic, Generation and GenerationCor at commit
   fdb5cad17d11550228cf8dbaf6216e69fc3d2d82. -/
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWConformalRadius
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.CarLengthArea
import LatticeProb.LQG.QuantumZipper.Proofs.Loewner.CoreArc1
import LatticeProb.LQG.QuantumZipper.Proofs.RS.TraceMain

/-!
# Generation of forward Loewner hulls by the trace

Uniform convergence of the radial inverse maps to the continuous trace
identifies the forward Loewner domain as a component of the trace complement.
The proof uses a short inverse-image semicircle from Wolff's lemma.
-/

noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

variable {W : ℝ → ℝ} {t : ℝ}

/-- The point `r e^{iθ}` lies in `H` for `r > 0`, `0 < θ < π`. -/
private theorem ofReal_mul_exp_mem_H {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    (r : ℂ) * exp (θ * I) ∈ H := by
  show 0 < ((r : ℂ) * exp (θ * I)).im
  simp only [mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul, add_zero]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

/-- **Arc length bound (own elementary proof).** For `g` holomorphic on `H`, `r > 0` and
`0 < a ≤ b < π`, `‖g(r e^{ib}) − g(r e^{ia})‖` is at most the length of the image of the whole
semicircle, `∫⁻_{(0,π)} ‖g'(r e^{iθ})‖ r dθ`. -/
private theorem ofReal_norm_sub_le_semicircle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H) {r : ℝ}
    (hr : 0 < r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ENNReal.ofReal ‖g (r * exp (b * I)) - g (r * exp (a * I))‖ ≤
      ∫⁻ θ in Ioo 0 π, ‖deriv g (r * exp (θ * I))‖ₑ * ENNReal.ofReal r := by
  set γ : ℝ → ℂ := fun θ => (r : ℂ) * exp (θ * I) with hγ
  set F' : ℝ → ℂ := fun θ => deriv g (γ θ) * (γ θ * I) with hF'
  have hsub : Icc a b ⊆ Ioo 0 π := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hγH : ∀ θ ∈ Ioo 0 π, γ θ ∈ H := fun θ hθ => ofReal_mul_exp_mem_H hr hθ
  have hγc : Continuous γ := by fun_prop
  have hγd : ∀ θ : ℝ, HasDerivAt γ (γ θ * I) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ) * I)) (1 * I) θ :=
      (hasDerivAt_id θ).ofReal_comp.mul_const I
    have h2 := (h1.cexp).const_mul (r : ℂ)
    have he : γ θ * I = (r : ℂ) * (exp (θ * I) * (1 * I)) := by
      show (r : ℂ) * exp (θ * I) * I = _
      ring
    rw [he]
    exact h2
  have hderiv : ∀ θ ∈ uIcc a b, HasDerivAt (fun θ => g (γ θ)) (F' θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hab] at hθ
    have hgd : DifferentiableAt ℂ g (γ θ) :=
      (hg _ (hγH θ (hsub hθ))).differentiableAt (isOpen_H.mem_nhds (hγH θ (hsub hθ)))
    exact hgd.hasDerivAt.comp θ (hγd θ)
  have hcont : ContinuousOn F' (Icc a b) := by
    have hdc : ContinuousOn (deriv g) H := (hg.deriv isOpen_H).continuousOn
    exact (hdc.comp hγc.continuousOn fun θ hθ => hγH θ (hsub hθ)).mul
      (hγc.continuousOn.mul continuousOn_const)
  have hint : IntervalIntegrable F' volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnormF : ∀ θ, ‖F' θ‖ = ‖deriv g (γ θ)‖ * r := by
    intro θ
    simp only [hF', hγ, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hIoc : IntegrableOn (fun θ => ‖F' θ‖) (Ioc a b) :=
    (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  calc ENNReal.ofReal ‖g (γ b) - g (γ a)‖
      = ENNReal.ofReal ‖∫ θ in a..b, F' θ‖ := by rw [hFTC]
    _ ≤ ENNReal.ofReal (∫ θ in a..b, ‖F' θ‖) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hab)
    _ = ∫⁻ θ in Ioc a b, ENNReal.ofReal ‖F' θ‖ := by
        rw [intervalIntegral.integral_of_le hab]
        exact ofReal_integral_eq_lintegral_ofReal hIoc
          (Eventually.of_forall fun θ => norm_nonneg _)
    _ ≤ ∫⁻ θ in Ioo 0 π, ENNReal.ofReal ‖F' θ‖ :=
        lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)
    _ = ∫⁻ θ in Ioo 0 π, ‖deriv g (γ θ)‖ₑ * ENNReal.ofReal r := by
        congr 1
        funext θ
        rw [hnormF, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- The inverse forward maps are uniformly bounded on the unit half-disk
through a compact time interval. -/
theorem exists_uniform_fwdMapInv_bound {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R₀ : ℝ, ∀ s ∈ Icc 0 t, ∀ w ∈ H, ‖w‖ < 1 → ‖fwdMapInv W s w‖ < R₀ := by
  -- the uniform bound `R₀` of `f̂_s` on the unit half-disk
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW.continuousOn (s := Icc 0 t))
  have hM' : ∀ x ∈ Icc (0 : ℝ) t, |W x| ≤ M := fun x hx => by
    simpa [Real.norm_eq_abs] using hM x hx
  let R₀ : ℝ := 2 + 24 * M + 8 * Real.sqrt t
  have hM0 : 0 ≤ M := (abs_nonneg (W 0)).trans (hM' 0 ⟨le_rfl, ht⟩)
  have hR : ∀ s ∈ Icc (0 : ℝ) t, ∀ w ∈ H, ‖w‖ < 1 → ‖fwdMapInv W s w‖ < R₀ := by
    intro s hs w hw hw1
    set V : ℝ → ℝ := fun r => W (s - r) - W s with hVdef
    have hV : Continuous V := by fun_prop
    have hV0 : V 0 = 0 := by simp [hVdef]
    rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev W hW hW0 hs.1 hw]
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      obtain ⟨u, hu⟩ := exists_isReverseSol V hV w hw 0 le_rfl
      rw [revMap_eq V hV w le_rfl le_rfl hu, (hu.2 0 ⟨le_rfl, le_rfl⟩).2]
      simp only [hV0, Complex.ofReal_zero, sub_zero, intervalIntegral.integral_same]
      linarith [Real.sqrt_nonneg t]
    · have hVb : ∀ r ∈ Icc 0 s, |V r| ≤ 2 * M := by
        intro r hr
        have hz := hM' (s - r) ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩
        have hs' := hM' s hs
        exact (abs_sub _ _).trans (by linarith)
      have hmap := CoreArc.norm_revMap_sub_le hV hV0 h hVb hw
      have hsum := norm_add_le (revMap V s w - w) w
      rw [sub_add_cancel] at hsum
      linarith [Real.sqrt_le_sqrt hs.2]
  exact ⟨R₀, hR⟩


/-- Choose the input scale in Wolff's estimate small enough for a given
distance, image lower bound, and radial convergence scale. -/
theorem exists_semicircle_scale {d m y₀ : ℝ} (hdpos : 0 < d) (hm : 0 < m)
    (hy₀ : 0 < y₀) (R₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε ≤ m ∧ ε ≤ y₀ ∧
      2 * π ^ 2 * R₀ ^ 2 / Real.log (1 / ε) < (d / 2) ^ 2 := by
  set K := 2 * π ^ 2 * R₀ ^ 2 / (d / 2) ^ 2 with hK
  set ε := min (min (1 / 2) m) (min y₀ (Real.exp (-(K + 1)))) with hεdef
  have hε0 : 0 < ε := by
    have := Real.exp_pos (-(K + 1)); have : (0 : ℝ) < y₀ := hy₀
    positivity
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hεm : ε ≤ m := (min_le_left _ _).trans (min_le_right _ _)
  have hεy : ε ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hlogε : K + 1 ≤ Real.log (1 / ε) := by
    have h1 : Real.log ε ≤ -(K + 1) := by
      rw [← Real.log_exp (-(K + 1))]
      exact Real.log_le_log hε0 ((min_le_right _ _).trans (min_le_right _ _))
    rw [one_div, Real.log_inv]; linarith
  have hK0 : K * (d / 2) ^ 2 = 2 * π ^ 2 * R₀ ^ 2 := by
    rw [hK]; field_simp
  have hc : 2 * π ^ 2 * R₀ ^ 2 / Real.log (1 / ε) < (d / 2) ^ 2 := by
    have hlog : 0 < Real.log (1 / ε) := by
      have : 0 ≤ K := by rw [hK]; positivity
      linarith
    rw [div_lt_iff₀ hlog]
    have hd2 : 0 < (d / 2) ^ 2 := by positivity
    nlinarith
  exact ⟨ε, hε0, hε1, hεm, hεy, hc⟩

/-- **GEN, step 5 (Wolff).** If `f̂_s` is bounded by `R₀` on the unit half-disk and
`0 < ε < 1`, there is a radius `r ∈ (ε², ε)` such that every point `f̂_s w`, `w ∈ H`, `|w| = r`,
satisfies `‖f̂_s w − f̂_s(ir)‖² ≤ 2π²R₀²/log(1/ε)`. -/
theorem exists_semicircle_close (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    {R₀ : ℝ} (hR : ∀ w ∈ H, ‖w‖ < 1 → ‖fwdMapInv W s w‖ < R₀) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ r ∈ Ioo (ε ^ 2) ε, ∀ w ∈ H, ‖w‖ = r →
      ‖fwdMapInv W s w - fwdMapInv W s (r * I)‖ ^ 2 ≤ 2 * π ^ 2 * R₀ ^ 2 / Real.log (1 / ε) := by
  set U : Set ℂ := {z : ℂ | 0 < z.im ∧ ‖z‖ < 1} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
  have hUH : U ⊆ H := fun z hz => hz.1
  have hg : DifferentiableOn ℂ (fwdMapInv W s) H := fun z hz =>
    (differentiableAt_fwdMapInv hW hW0 hs hz).differentiableWithinAt
  have hd : DifferentiableOn ℂ (fwdMapInv W s) U := hg.mono hUH
  have hi : InjOn (fwdMapInv W s) U := (injOn_fwdMapInv hW hW0 hs).mono hUH
  have hRimg : fwdMapInv W s '' U ⊆ ball 0 R₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (hR z hz.1 hz.2)
  have hsub : {z : ℂ | 0 < z.im ∧ ‖z - ((0 : ℝ) : ℂ)‖ < ε} ⊆ U := fun z hz =>
    ⟨hz.1, by simpa using hz.2.trans hε1⟩
  obtain ⟨r, hr, hfin, hb⟩ :=
    CA.Car.exists_short_semicircle_finite hU hd hi hRimg hε0 hε1 hsub
  simp only [Complex.ofReal_zero, zero_add] at hfin hb
  set L := ∫⁻ θ in Ioo 0 π, ‖deriv (fwdMapInv W s) (r * exp (θ * I))‖ₑ * ENNReal.ofReal r
    with hL
  have hr0 : 0 < r := (pow_pos hε0 2).trans hr.1
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).2 hε1)
  have hc0 : 0 ≤ 2 * π ^ 2 * R₀ ^ 2 / Real.log (1 / ε) := by positivity
  have hLsq : L.toReal ^ 2 ≤ 2 * π ^ 2 * R₀ ^ 2 / Real.log (1 / ε) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0] at this
  refine ⟨r, hr, fun w hw hwr => ?_⟩
  have hwim : 0 < w.im := hw
  have hθ : arg w ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hwim.le) fun h => ?_,
      arg_lt_pi_iff.2 (Or.inr hwim.ne')⟩
    exact hwim.ne' (arg_eq_zero_iff.1 h.symm).2
  have hw_eq : (r : ℂ) * exp (arg w * I) = w := by
    rw [← hwr]; exact norm_mul_exp_arg_mul_I w
  have hi_eq : (r : ℂ) * exp (((π / 2 : ℝ) : ℂ) * I) = r * I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, exp_pi_div_two_mul_I]
  have hpi2 : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have key : ENNReal.ofReal ‖fwdMapInv W s w - fwdMapInv W s (r * I)‖ ≤ L := by
    rcases le_total (arg w) (π / 2) with h | h
    · have := ofReal_norm_sub_le_semicircle hg hr0 hθ.1 h hpi2.2
      rwa [hw_eq, hi_eq, norm_sub_rev] at this
    · have := ofReal_norm_sub_le_semicircle hg hr0 hpi2.1 h hθ.2
      rwa [hw_eq, hi_eq] at this
  have hle : ‖fwdMapInv W s w - fwdMapInv W s (r * I)‖ ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 key
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hLsq

/-- **GEN (no path from the hull to the outside).** Rohde–Schramm Thm 4.1 (p. 19), Kemppainen
Thm 6.4 (p. 109); own adaptation via Wolff's lemma (see the module docstring). Let `W` be
continuous with `W 0 = 0` and `t ≥ 0`; assume the radial limits `f̂_s(iy) → trace W s` hold
uniformly in `s ∈ [0,t]` and `trace W` is continuous on `[0,t]`. Then no path in
`H \ trace W '' [0,t]` joins a point of `K_t` to a point of `H \ K_t`. -/
theorem gen_no_path (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hunif : TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 t))
    (hcont : ContinuousOn (trace W) (Icc 0 t))
    {p q : ℂ} (hp : p ∈ fwdHull W t) (hq : q ∈ H \ fwdHull W t)
    (β : Path p q) (hβ : ∀ u, β u ∈ H \ trace W '' Icc 0 t) : False := by
  set A := trace W '' Icc 0 t with hAdef
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  have hAne : A.Nonempty := ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩
  obtain ⟨R₀, hR⟩ := exists_uniform_fwdMapInv_bound hW hW0 ht
  -- the distance `d` between the path and `A`
  obtain ⟨u₁, -, hu₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((continuous_infDist_pt A).comp β.continuous).continuousOn
  set d := infDist (β u₁) A with hd
  have hdpos : 0 < d := (hAc.isClosed.notMem_iff_infDist_pos hAne).1 (hβ u₁).2
  have hdist : ∀ u, ∀ a ∈ A, d ≤ dist (β u) a := fun u a ha =>
    (hu₁ (mem_univ u)).trans (infDist_le_dist_of_mem ha)
  -- the lower bound `m` for `Im f_s q`
  obtain ⟨m, hm, hmq⟩ := CoreArc.exists_im_lower_of_isCompact hW ht isCompact_singleton
    (singleton_subset_iff.2 hq)
  -- the radial scale `y₀`
  obtain ⟨y₀, hy₀, hy₀s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    ((Metric.tendstoUniformlyOn_iff.1 hunif) (d / 2) (by positivity))
  obtain ⟨ε, hε0, hε1, hεm, hεy, hc⟩ := exists_semicircle_scale hdpos hm hy₀ R₀
  -- step 1: the last point of the path in `K_t`
  set γ : ℝ → ℂ := fun x => β.extend x with hγdef
  have hγc : Continuous γ := β.continuous_extend
  have hγ : ∀ x, γ x ∈ H \ A := fun x => hβ _
  have hγu : ∀ x, ∃ u, γ x = β u := fun x => ⟨_, rfl⟩
  set S := {x ∈ Icc (0 : ℝ) 1 | γ x ∈ fwdHull W t} with hSdef
  have hSeq : S = Icc 0 1 ∩ (γ ⁻¹' (H \ fwdHull W t))ᶜ := by
    ext x
    simp only [hSdef, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, Set.mem_sdiff,
      not_and, not_not]
    exact and_congr_right fun _ => ⟨fun h _ => h, fun h => h (hγ x).1⟩
  have hSc : IsClosed S := by
    rw [hSeq]
    exact isClosed_Icc.inter ((FwdHolo.isOpen_compl_fwdHull hW ht).preimage hγc).isClosed_compl
  have hSbdd : BddAbove S := ⟨1, fun x hx => hx.1.2⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [hγdef] using hp⟩
  set u₀ := sSup S with hu₀
  have hu₀S : u₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSbdd
  have hafter : ∀ x ∈ Ioc u₀ 1, γ x ∉ fwdHull W t := fun x hx hK =>
    absurd (le_csSup hSbdd ⟨⟨hu₀S.1.1.trans hx.1.le, hx.2⟩, hK⟩) (not_le.2 hx.1)
  -- step 4: the time `s`
  obtain ⟨s, hs, hp's, hsmall⟩ :=
    CoreArc.exists_small_of_mem_fwdHull hW (hγ u₀).1 ht hu₀S.2 (pow_pos hε0 2)
  have hsI : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
  -- step 5: the Wolff radius `r`
  obtain ⟨r, hr, hclose⟩ := exists_semicircle_close hW hW0 hs.1 (hR s hsI) hε0 hε1
  have hr0 : 0 < r := (pow_pos hε0 2).trans hr.1
  -- step 6: intermediate value theorem
  have hcomp : ∀ x ∈ Icc u₀ 1, γ x ∈ H \ fwdHull W s := by
    intro x hx
    refine ⟨(hγ x).1, ?_⟩
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]; exact hp's
    · exact fun hK => hafter x ⟨h, hx.2⟩ (fwdHull_mono.1 hs.2.le hK)
  have hgc : ContinuousOn (fun x => ‖fwdMap W s (γ x)‖) (Icc u₀ 1) := fun x hx =>
    (((FwdHolo.differentiableOn_fwdMap hW hs.1 (γ x) (hcomp x hx)).differentiableAt
      ((FwdHolo.isOpen_compl_fwdHull hW hs.1).mem_nhds (hcomp x hx)) |>.continuousAt).comp
      hγc.continuousAt).norm.continuousWithinAt
  have hga : ‖fwdMap W s (γ u₀)‖ ≤ r := by
    have : ε ^ 2 < r := hr.1
    linarith
  have hgb : r ≤ ‖fwdMap W s (γ 1)‖ := by
    have h1 : γ 1 = q := by simp [hγdef]
    rw [h1]
    have := hmq q rfl s hsI
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (fwdMap W s q))
    linarith [hr.2]
  obtain ⟨x, hx, hgx⟩ :=
    intermediate_value_Icc hu₀S.1.2 hgc ⟨hga, hgb⟩
  set z := γ x with hz
  have hzc := hcomp x hx
  set w := fwdMap W s z with hw
  have hwH : w ∈ H := FwdHolo.mapsTo_fwdMap hW hs.1 hzc
  have hzw : fwdMapInv W s w = z := fwdMapInv_fwdMap_domain hW hW0 hs.1 hzc
  have h1 := hclose w hwH hgx
  rw [hzw] at h1
  have h1' : ‖z - fwdMapInv W s (r * I)‖ < d / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt hc)
  have h2 : dist (trace W s) (fwdMapInv W s (r * I)) < d / 2 :=
    hy₀s ⟨hr0, hr.2.trans_le hεy⟩ s hsI
  have h3 : dist z (trace W s) < d := by
    rw [dist_comm] at h2
    calc dist z (trace W s) ≤ dist z (fwdMapInv W s (r * I)) +
          dist (fwdMapInv W s (r * I)) (trace W s) := dist_triangle _ _ _
      _ < d / 2 + d / 2 := by rw [dist_eq_norm]; exact add_lt_add h1' h2
      _ = d := by ring
  obtain ⟨u, hu⟩ := hγu x
  have := hdist u (trace W s) ⟨s, hsI, rfl⟩
  rw [← hu] at this
  linarith

/-- `H_t` avoids the trace: `H \ K_t ⊆ H \ trace W '' [0,t]` (TR5). -/
theorem compl_fwdHull_subset_compl_trace (hW : Continuous W) (hW0 : W 0 = 0)
    (hunif : TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 t)) :
    H \ fwdHull W t ⊆ H \ trace W '' Icc 0 t := by
  rintro z ⟨hzH, hzK⟩
  refine ⟨hzH, ?_⟩
  rintro ⟨s, hs, rfl⟩
  exact trace_mem_compl_fwdDomain hW hW0 hs.1 (hunif.tendsto_at hs)
    ⟨hzH, fun hk => hzK (fwdHull_mono.1 hs.2 hk)⟩

/-- `H_t` is preconnected: it is the image of `H` under the continuous map `f̂_t`. -/
theorem isPreconnected_compl_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) :
    IsPreconnected (H \ fwdHull W t) := by
  rw [← image_fwdMapInv_domain hW hW0 ht]
  have hH : IsPreconnected H :=
    (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  exact hH.image _ fun z hz => (continuousAt_fwdMapInv hW hW0 ht hz).continuousWithinAt

/-- **GEN-a, general base point.** For every `x ∈ H_t`, `H_t` is the connected component of
`H \ trace W '' [0,t]` containing `x`. -/
theorem compl_fwdHull_eq_connectedComponentIn (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hunif : TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 t))
    (hcont : ContinuousOn (trace W) (Icc 0 t)) {x : ℂ} (hx : x ∈ H \ fwdHull W t) :
    H \ fwdHull W t = connectedComponentIn (H \ trace W '' Icc 0 t) x := by
  have hsub := compl_fwdHull_subset_compl_trace hW hW0 hunif
  refine subset_antisymm
    ((isPreconnected_compl_fwdHull hW hW0 ht).subset_connectedComponentIn hx hsub) ?_
  intro y hy
  have hAc : IsCompact (trace W '' Icc 0 t) := isCompact_Icc.image_of_continuousOn hcont
  have hopen : IsOpen (H \ trace W '' Icc 0 t) := isOpen_H.sdiff hAc.isClosed
  have hCo : IsOpen (connectedComponentIn (H \ trace W '' Icc 0 t) x) :=
    hopen.connectedComponentIn
  have hCc : IsConnected (connectedComponentIn (H \ trace W '' Icc 0 t) x) :=
    isConnected_connectedComponentIn_iff.2 (hsub hx)
  have hCp := (hCo.isConnected_iff_isPathConnected).1 hCc
  have hyH : y ∈ H := (connectedComponentIn_subset _ _ hy).1
  refine ⟨hyH, fun hyK => ?_⟩
  have hj := hCp.joinedIn y hy x (mem_connectedComponentIn (hsub hx))
  exact gen_no_path hW hW0 ht hunif hcont hyK hx hj.somePath
    fun u => connectedComponentIn_subset _ _ (hj.somePath_mem u)


/-- **Bridge from the TR3/TR4 bound.** A radial bound `‖f̂_s(iy) − trace W s‖ ≤ C y^δ`
(`δ > 0`) on `[0,t] × (0,1]` (the shape of `trace_of_radialBound` and `ae_sleTrace_good`)
gives the uniform radial convergence hypothesis of `gen_no_path`. -/
theorem tendstoUniformlyOn_fwdMapInv_mul_I_of_bound {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Icc 0 t, ∀ y ∈ Ioc (0 : ℝ) 1, ‖fwdMapInv W s (y * I) - trace W s‖ ≤ C * y ^ δ) :
    TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 t) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨y₁, hy₁, hlt⟩ := exists_mul_rpow_lt (K := |C|) hδ hε
  filter_upwards [Ioc_mem_nhdsGT_zero hy₁.1] with y hy s hs
  rw [dist_comm, dist_eq_norm]
  have hyδ : y ^ δ ≤ y₁ ^ δ := Real.rpow_le_rpow hy.1.le hy.2 hδ.le
  calc ‖fwdMapInv W s (y * I) - trace W s‖ ≤ C * y ^ δ := h s hs y ⟨hy.1, hy.2.trans hy₁.2⟩
    _ ≤ |C| * y ^ δ := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hy.1.le δ)
    _ ≤ |C| * y₁ ^ δ := mul_le_mul_of_nonneg_left hyδ (abs_nonneg C)
    _ < ε := hlt

end QuantumZipper.Thm18Asm.LWFar
