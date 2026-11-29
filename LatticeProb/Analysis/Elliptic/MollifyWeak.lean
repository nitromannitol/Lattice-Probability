import LatticeProb.Analysis.Elliptic.MollifyL2
import LatticeProb.Analysis.Elliptic.WeakCutoff

/-!
# Elements with compact support and weak gradient lie in the zero-boundary closure

A function of `L²(U)` with compact support inside `U` and weak coordinate derivatives in `L²(U)` is
a limit, in the `H¹` norm, of mollifications by smooth kernels of shrinking support. The
mollifications are test functions, and their derivatives are the mollifications of the weak
derivatives. This is Theorem 7.4 and the remark of Gilbarg–Trudinger, *Elliptic Partial Differential
Equations of Second Order*, 2nd ed., Springer 1983, §7.5, p. 154 (functions of `W^{1,p}_loc(Ω)` with
compact support belong to `W^{1,p}_0(Ω)`), together with Lemma 7.2 (§7.2, p. 148, convergence of
mollifications in `L^p`) and Lemma 7.3 (§7.3, `D^α u_h = (D^α u)_h`).
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

variable {d : ℕ} {U : Set (Fin d → ℝ)}

/-- The weak identity extends from tests supported in `U` to every smooth compactly supported
test on the whole space, for functions vanishing outside a compact subset of `U`. -/
theorem weak_identity_all_tests {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hfK : ∀ x, x ∉ K → f x = 0) (hgK : ∀ i x, x ∉ K → g i x = 0)
    (hweak : ∀ (ψ : TestFunction U) (i : Fin d),
      (∫ x, f x * (ψ.deriv i).val x) = -(∫ x, g i x * ψ.val x))
    (ψ : (Fin d → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (_hψc : HasCompactSupport ψ)
    (i : Fin d) : (∫ x, f x * partialDeriv i ψ x) = -(∫ x, g i x * ψ x) := by
  obtain ⟨χ, -, V, hVo, hKV, hV1⟩ := exists_cutoff_nhds_one hK hU hKU
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : TestFunction U, ψ'.val = fun x => χ.val x * ψ x :=
    ⟨⟨fun x => χ.val x * ψ x, χ.smooth.mul hψ, χ.compact.mul_right,
      tsupport_mul_subset_left.trans χ.supported⟩, rfl⟩
  have hd : ∀ x ∈ V, partialDeriv i χ.val x = 0 := by
    intro x hx
    have h : χ.val =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hVo.mem_nhds hx) hV1
    simp [partialDeriv, h.fderiv_eq]
  have hpt1 : ∀ x, f x * (ψ'.deriv i).val x = f x * partialDeriv i ψ x := by
    intro x
    by_cases hx : x ∈ K
    · have hxV := hKV hx
      have hdv : (ψ'.deriv i).val x = partialDeriv i (fun y => χ.val y * ψ y) x := by
        change partialDeriv i ψ'.val x = _
        rw [hψ']
      rw [hdv, partialDeriv_mul χ.smooth hψ, hd x hxV, hV1 x hxV]
      simp
    · simp [hfK x hx]
  have hpt2 : ∀ x, g i x * ψ'.val x = g i x * ψ x := by
    intro x
    by_cases hx : x ∈ K
    · rw [hψ']
      show g i x * (χ.val x * ψ x) = g i x * ψ x
      rw [hV1 x (hKV hx), one_mul]
    · simp [hgK i x hx]
  have := hweak ψ' i
  simpa only [hpt1, hpt2] using this

/-- **The mollification commutes with the weak derivative** (Gilbarg–Trudinger, 2nd ed., §7.3,
Lemma 7.3): `∂ᵢ (k ⋆ f) = k ⋆ gᵢ` for a smooth kernel `k` of compact support. -/
theorem partialDeriv_mollify {k f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 volume) (hkd : ContDiff ℝ (⊤ : ℕ∞) k) (hks : HasCompactSupport k)
    (hweak : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∀ i : Fin d, (∫ x, f x * partialDeriv i ψ x) = -(∫ x, g i x * ψ x))
    (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (mollify k f) x = mollify k (g i) x := by
  have hk1 : ContDiff ℝ 1 k := hkd.of_le (by exact_mod_cast le_top)
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hD := hks.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc hk1 x
  have h1 : partialDeriv i (mollify k f) x =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun a => fderiv ℝ k a (Pi.single i 1)) x := by
    rw [mollify_eq_convolution]
    unfold partialDeriv
    rw [hD.fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hloc (hks.fderiv ℝ)
      (hk1.continuous_fderiv one_ne_zero) x (Pi.single i 1)
  have h2 : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun a => fderiv ℝ k a (Pi.single i 1)) x = ∫ t, f t * partialDeriv i k (x - t) := by
    simp [convolution_def, partialDeriv]
  have hψd : ∀ t, partialDeriv i (fun t => k (x - t)) t = -partialDeriv i k (x - t) := by
    intro t
    have hk' : HasFDerivAt k (fderiv ℝ k (x - t)) (x - t) :=
      (hkd.differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt (fun s : Fin d → ℝ => x - s)
        (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) t := (hasFDerivAt_id t).const_sub x
    have h4 := hk'.comp t h3
    have h5 : fderiv ℝ (fun s => k (x - s)) t =
        (fderiv ℝ k (x - t)).comp (-(ContinuousLinearMap.id ℝ (Fin d → ℝ))) := h4.fderiv
    unfold partialDeriv
    rw [h5]
    simp
  have hw := hweak (fun t => k (x - t)) (hkd.comp (contDiff_const.sub contDiff_id))
    (hks.comp_homeomorph (Homeomorph.subLeft x)) i
  simp only [hψd, mul_neg, integral_neg, neg_inj] at hw
  rw [h1, h2, hw]
  rfl

/-- The mollification of a function supported in a compact `K ⊆ U` is a test function, once the
radius of the kernel is below a fixed `r > 0`. -/
theorem exists_mollify_testFunction {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 volume)
    (hfK : ∀ x, x ∉ K → f x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ContDiffBump (0 : Fin d → ℝ), ρ.rOut < r →
      ∃ φ : TestFunction U, φ.val = mollify (ρ.normed volume) f := by
  obtain ⟨δ, hδpos, hδ⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδpos, fun ρ hρ => ?_⟩
  obtain ⟨-, -, hkd, hks, hksupp⟩ := bump_normed_facts ρ
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (mollify (ρ.normed volume) f) := by
    rw [mollify_eq_convolution]
    exact hks.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf.locallyIntegrable one_le_two) hkd
  have hvanish : ∀ x, x ∉ Metric.cthickening δ K → mollify (ρ.normed volume) f x = 0 := by
    intro x hx
    unfold mollify
    have h0 : ∀ t, f t * ρ.normed volume (x - t) = 0 := by
      intro t
      by_cases ht : t ∈ K
      · have hk0 : ρ.normed volume (x - t) = 0 := by
          by_contra hne
          have hlt := hksupp (x - t) hne
          apply hx
          exact Metric.mem_cthickening_of_dist_le x t δ K ht
            (by rw [dist_eq_norm]; exact (hlt.trans hρ).le)
        simp [hk0]
      · simp [hfK t ht]
    simp [h0]
  have hsupp : Function.support (mollify (ρ.normed volume) f) ⊆ Metric.cthickening δ K := by
    intro x hx
    by_contra h
    exact hx (hvanish x h)
  have htsupp : tsupport (mollify (ρ.normed volume) f) ⊆ Metric.cthickening δ K :=
    closure_minimal hsupp Metric.isClosed_cthickening
  exact ⟨⟨mollify (ρ.normed volume) f, hsmooth,
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) htsupp,
    htsupp.trans hδ⟩, rfl⟩

/-- **A compactly supported element with weak gradient lies in the zero-boundary closure.**
(Gilbarg–Trudinger, 2nd ed., §7.5, p. 154: functions of `W^{1,p}_loc(Ω)` with compact support
belong to `W^{1,p}_0(Ω)`.) -/
theorem mem_closure_graph_of_compact_support (hU : IsOpen U) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (v : H1Product U)
    (hv0 : ∀ᵐ x ∂volume.restrict U, x ∉ K → v 0 x = 0)
    (hvi : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict U, x ∉ K → v i.succ x = 0)
    (hweak : ∀ (ψ : TestFunction U) (i : Fin d),
      (∫ x in U, v 0 x * (ψ.deriv i).val x) = -(∫ x in U, v i.succ x * ψ.val x)) :
    v ∈ closure (Set.range (TestFunction.graph (U := U))) := by
  -- the whole-space representatives
  obtain ⟨f, hfdef⟩ : ∃ f : (Fin d → ℝ) → ℝ, f = K.indicator fun x => v 0 x := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : Fin d → (Fin d → ℝ) → ℝ,
      g = fun i => K.indicator fun x => v i.succ x := ⟨_, rfl⟩
  have hfK : ∀ x, x ∉ K → f x = 0 := fun x hx => by rw [hfdef, Set.indicator_of_notMem hx]
  have hgK : ∀ i x, x ∉ K → g i x = 0 := fun i x hx => by
    rw [hgdef]; exact Set.indicator_of_notMem hx _
  have hfae : ∀ᵐ x ∂volume.restrict U, v 0 x = f x := by
    filter_upwards [hv0] with x hx
    by_cases hxK : x ∈ K
    · rw [hfdef, Set.indicator_of_mem hxK]
    · rw [hfK x hxK, hx hxK]
  have hgae : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict U, v i.succ x = g i x := fun i => by
    filter_upwards [hvi i] with x hx
    by_cases hxK : x ∈ K
    · rw [hgdef]; exact (Set.indicator_of_mem hxK _).symm
    · rw [hgK i x hxK, hx hxK]
  have hrestr : volume.restrict K ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  have hfmem : MemLp f 2 volume := by
    rw [hfdef, memLp_indicator_iff_restrict hK.measurableSet]
    exact (Lp.memLp (v 0)).mono_measure hrestr
  have hgmem : ∀ i, MemLp (g i) 2 volume := fun i => by
    rw [hgdef]
    show MemLp (K.indicator fun x => v i.succ x) 2 volume
    rw [memLp_indicator_iff_restrict hK.measurableSet]
    exact (Lp.memLp (v i.succ)).mono_measure hrestr
  -- the weak identity on the whole space
  have hW : ∀ (ψ : TestFunction U) (i : Fin d),
      (∫ x, f x * (ψ.deriv i).val x) = -(∫ x, g i x * ψ.val x) := by
    intro ψ i
    have e0 : (∫ x in U, f x * (ψ.deriv i).val x) = ∫ x, f x * (ψ.deriv i).val x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hfK x fun h => hx (hKU h), zero_mul]
    have e1 : (∫ x in U, g i x * ψ.val x) = ∫ x, g i x * ψ.val x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hgK i x fun h => hx (hKU h), zero_mul]
    have e2 : (∫ x in U, v 0 x * (ψ.deriv i).val x) = ∫ x in U, f x * (ψ.deriv i).val x :=
      integral_congr_ae (by filter_upwards [hfae] with x hx; rw [hx])
    have e3 : (∫ x in U, v i.succ x * ψ.val x) = ∫ x in U, g i x * ψ.val x :=
      integral_congr_ae (by filter_upwards [hgae i] with x hx; rw [hx])
    rw [← e0, ← e1, ← e2, ← e3]
    exact hweak ψ i
  have hWall := weak_identity_all_tests hK hU hKU hfK hgK hW
  obtain ⟨r, hr, hrψ⟩ := exists_mollify_testFunction hK hU hKU hfmem hfK
  -- the mollifying bump functions
  let s : ℕ → ℝ := fun n => r / (((n + 2 : ℕ)) : ℝ)
  have hspos : ∀ n, 0 < s n := fun n => by
    show 0 < r / ((n + 2 : ℕ) : ℝ)
    positivity
  have hslt : ∀ n, s n < r := fun n => by
    show r / ((n + 2 : ℕ) : ℝ) < r
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hstend : Tendsto s atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 2)
  let bump : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n =>
    ⟨s n / 2, s n, half_pos (hspos n), half_lt_self (hspos n)⟩
  choose φ hφ using fun n => hrψ (bump n) (hslt n)
  have hker := fun n => bump_normed_facts (bump n)
  -- derivatives of the mollifications
  have hderiv : ∀ n (i : Fin d), (fun x => ((φ n).deriv i).val x) =
      mollify ((bump n).normed volume) (g i) := by
    intro n i
    funext x
    change partialDeriv i (φ n).val x = _
    rw [hφ n]
    exact partialDeriv_mollify hfmem (hker n).2.2.1 (hker n).2.2.2.1 hWall i x
  -- convergence in `H1Product U`
  have hrOut : Tendsto (fun n => (bump n).rOut) atTop (nhds 0) := hstend
  have hmem_phi : ∀ n, MemLp (φ n).val 2 volume := fun n =>
    (φ n).smooth.continuous.memLp_of_hasCompactSupport (φ n).compact
  have hlim : Tendsto (fun n => (φ n).graph) atTop (nhds v) := by
    refine tendsto_h1_of_integrals ?_ fun i => ?_
    · have hconv := tendsto_integral_sq_mollify_sub hfmem hrOut
      refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hconv
      have hmemn : MemLp (fun x => mollify ((bump n).normed volume) f x - f x) 2 volume := by
        have := hmem_phi n
        rw [hφ n] at this
        exact this.sub hfmem
      calc (∫ x in U, ((φ n).graph 0 x - v 0 x) ^ 2)
          = ∫ x in U, (mollify ((bump n).normed volume) f x - f x) ^ 2 := by
            apply integral_congr_ae
            filter_upwards [(φ n).graph_zero_ae, hfae] with x h1 h2
            rw [h1, h2, hφ n]
        _ ≤ ∫ x, (mollify ((bump n).normed volume) f x - f x) ^ 2 :=
            setIntegral_le_integral hmemn.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
    · have hconv := tendsto_integral_sq_mollify_sub (hgmem i) hrOut
      refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hconv
      have hmemn : MemLp (fun x => mollify ((bump n).normed volume) (g i) x - g i x) 2 volume := by
        have := ((φ n).deriv i).smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          ((φ n).deriv i).compact
        have hd' : ((φ n).deriv i).val = mollify ((bump n).normed volume) (g i) := hderiv n i
        rw [hd'] at this
        exact this.sub (hgmem i)
      calc (∫ x in U, ((φ n).graph i.succ x - v i.succ x) ^ 2)
          = ∫ x in U, (mollify ((bump n).normed volume) (g i) x - g i x) ^ 2 := by
            apply integral_congr_ae
            filter_upwards [(φ n).graph_succ_ae i, hgae i] with x h1 h2
            rw [h1, h2, ← hderiv n i]
        _ ≤ ∫ x, (mollify ((bump n).normed volume) (g i) x - g i x) ^ 2 :=
            setIntegral_le_integral hmemn.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => Set.mem_range_self (φ n))

end LatticeProb.Elliptic.WeakDirichlet
