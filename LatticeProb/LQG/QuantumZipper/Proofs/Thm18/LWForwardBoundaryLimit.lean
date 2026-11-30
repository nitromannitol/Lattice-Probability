import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTraceGeneration
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWForwardSolutionHull
import LatticeProb.LQG.QuantumZipper.Proofs.Thm18.LWTraceHullClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform forward-map bounds near an untouched real point

The inverse images of sufficiently short semicircles near the driving
point lie close to the past trace. This bounds the forward map away
from zero in a half-ball separated from the trace and hull.
-/

noncomputable section

open Filter Set Metric Topology Complex MeasureTheory intervalIntegral
open scoped ENNReal Real

namespace QuantumZipper.Thm18Asm.LWFar

open QuantumZipper.RS

/-- On a half-ball near a point separated from the hull and past trace, the
forward maps have a uniform strictly positive lower bound in norm. -/
theorem exists_norm_lower_fwdMap_near_real {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T) {x : ℝ}
    (hcont : ContinuousOn (trace W) (Icc 0 T))
    (hunif : TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 T))
    (hxA : (x : ℂ) ∉ trace W '' Icc 0 T) (hxK : (x : ℂ) ∉ closure (fwdHull W T)) :
    ∃ ρ m : ℝ, 0 < ρ ∧ 0 < m ∧
      ∀ z ∈ ball (x : ℂ) ρ ∩ H, ∀ s ∈ Icc 0 T,
        z ∉ fwdHull W s ∧ m ≤ ‖fwdMap W s z‖ := by
  let A := trace W '' Icc 0 T
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  have hAne : A.Nonempty := ⟨trace W 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  let d₀ := infDist (x : ℂ) A
  have hd₀ : 0 < d₀ := (hA.isClosed.notMem_iff_infDist_pos hAne).1 hxA
  obtain ⟨ρ₀, hρ₀, hKball⟩ := Metric.mem_nhds_iff.1
    (isClosed_closure.isOpen_compl.mem_nhds hxK)
  let ρ := min ρ₀ (d₀ / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hd₀)
  let U := ball (x : ℂ) ρ ∩ H
  have hUD (s : ℝ) (hs : s ∈ Icc 0 T) : U ⊆ H \ fwdHull W s := by
    intro z hz
    have hc := hKball (ball_subset_ball (min_le_left _ _) hz.1)
    exact ⟨hz.2, fun hk => hc (subset_closure (fwdHull_mono.1 hs.2 hk))⟩
  let d := d₀ / 2
  have hdist : ∀ z ∈ U, ∀ a ∈ A, d ≤ dist z a := by
    intro z hz a ha
    have htri := dist_triangle (x : ℂ) z a
    have hdz : dist (x : ℂ) z < d := by
      rw [dist_comm]
      exact (show dist z (x : ℂ) < ρ from hz.1).trans_le (min_le_right _ _)
    have ha' : d₀ ≤ dist (x : ℂ) a := infDist_le_dist_of_mem ha
    dsimp only [d] at hdz ⊢
    linarith
  let q : ℂ := (x : ℂ) + (ρ / 2 : ℝ) * I
  have hq : q ∈ U := by
    constructor
    · rw [mem_ball, dist_eq_norm]
      have hq' : q - (x : ℂ) = (ρ / 2 : ℝ) * I := by dsimp [q]; ring
      rw [hq', norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      linarith
    · change 0 < q.im
      simp only [q, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero,
        mul_one, add_zero, zero_add]
      positivity
  obtain ⟨m, hm, hmq⟩ := CoreArc.exists_im_lower_of_isCompact hW hT isCompact_singleton
    (singleton_subset_iff.2 (hUD T ⟨hT, le_rfl⟩ hq))
  obtain ⟨R₀, hR⟩ := exists_uniform_fwdMapInv_bound hW hW0 hT
  have hdpos : 0 < d := half_pos hd₀
  -- the radial scale `y₀`
  obtain ⟨y₀, hy₀, hy₀s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    ((Metric.tendstoUniformlyOn_iff.1 hunif) (d / 2) (by positivity))
  obtain ⟨ε, hε0, hε1, hεm, hεy, hc⟩ := exists_semicircle_scale hdpos hm hy₀ R₀

  refine ⟨ρ, ε ^ 2, hρ, pow_pos hε0 2, fun z hz s hs => ⟨(hUD s hs hz).2, ?_⟩⟩
  by_contra! hsmall
  obtain ⟨r, hr, hclose⟩ := exists_semicircle_close hW hW0 hs.1 (hR s hs) hε0 hε1
  have hr0 : 0 < r := (pow_pos hε0 2).trans hr.1
  let γ (v : ℝ) : ℂ := (1 - v) • z + v • q
  have hγc : Continuous γ := by dsimp [γ]; fun_prop
  have hUconv : Convex ℝ U := (convex_ball _ _).inter
    (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear (0 : ℝ))
  have hγU : ∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ U := by
    intro v hv
    exact hUconv hz hq (sub_nonneg.mpr hv.2) hv.1 (by ring)
  have hfc : ContinuousOn (fun v => ‖fwdMap W s (γ v)‖) (Icc (0 : ℝ) 1) :=
    ((FwdHolo.differentiableOn_fwdMap hW hs.1).continuousOn.comp
      hγc.continuousOn (fun v hv => hUD s hs (hγU v hv))).norm
  have hleft : ‖fwdMap W s (γ 0)‖ ≤ r := by
    simpa only [γ, sub_zero, one_smul, zero_smul, add_zero] using
      (hsmall.trans hr.1).le
  have hright : r ≤ ‖fwdMap W s (γ 1)‖ := by
    simp only [γ, sub_self, zero_smul, one_smul, zero_add]
    exact hr.2.le.trans (hεm.trans ((hmq q rfl s hs).trans (im_le_norm _)))
  obtain ⟨v, hv, hvf⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hfc
    ⟨hleft, hright⟩
  let w := fwdMap W s (γ v)
  have hwH : w ∈ H := FwdHolo.mapsTo_fwdMap hW hs.1 (hUD s hs (hγU v hv))
  have hwf : fwdMapInv W s w = γ v :=
    fwdMapInv_fwdMap_domain hW hW0 hs.1 (hUD s hs (hγU v hv))
  have hsq := hclose w hwH hvf
  rw [hwf] at hsq
  have hinv : ‖γ v - fwdMapInv W s (r * I)‖ < d / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (hsq.trans_lt hc)
  have hrad : dist (trace W s) (fwdMapInv W s (r * I)) < d / 2 :=
    hy₀s ⟨hr0, hr.2.trans_le hεy⟩ s hs
  rw [dist_comm] at hrad
  have htri := dist_triangle (γ v) (fwdMapInv W s (r * I)) (trace W s)
  rw [dist_eq_norm (γ v) (fwdMapInv W s (r * I))] at htri
  have hdist' := hdist (γ v) (hγU v hv) (trace W s) ⟨s, hs, rfl⟩
  linarith


/-- A sequence of surviving complex starts converging to a real start
gives a real solution when the forward maps stay uniformly away from zero. -/
theorem exists_real_forwardSol_of_forwardMap_norm_lower {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {T x m : ℝ} (hT : 0 ≤ T) (hx : 0 < x) (hm : 0 < m)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ H) (hzlim : Tendsto z atTop (𝓝 (x : ℂ)))
    (halive : ∀ n, z n ∉ fwdHull W T)
    (hlower : ∀ n, ∀ t ∈ Icc 0 T, m ≤ ‖fwdMap W t (z n)‖) :
    ∃ u : ℝ → ℂ, IsForwardSol W (x : ℂ) T u ∧
      ∀ t ∈ Icc 0 T, (u t).im = 0 ∧ 0 < (u t).re := by
  let S := Icc (0 : ℝ) T
  let : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let : Nonempty S := ⟨⟨0, ⟨le_rfl, hT⟩⟩⟩
  choose v hv using fun n => exists_isForwardSol_of_not_mem_fwdHull hT (hz n) (halive n)
  have hvlow (n : ℕ) (t : ℝ) (ht : t ∈ S) : m ≤ ‖v n t‖ := by
    rw [← fwdMap_eq hW (hz n) (hv n) ht]
    exact hlower n t ht
  let F (n : ℕ) : C(S, ℂ) :=
    ⟨fun t => v n t, continuousOn_iff_continuous_domRestrict.1 (hv n).1⟩
  have hdist (i j : ℕ) :
      dist (F i) (F j) ≤ dist (z i) (z j) * Real.exp (4 / m ^ 2 * T) := by
    apply ContinuousMap.dist_le_iff_of_nonempty.2
    intro t
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_forwardSol hm hT (hv j) (hv i)
      (fun r hr => hvlow j r (Ico_subset_Icc_self hr))
      (fun r hr => (half_le_self hm.le).trans (hvlow i r (Ico_subset_Icc_self hr)))
      t.2
  have hcF : CauchySeq F := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.2
    have hcz := cauchySeq_iff_tendsto_dist_atTop_0.1 hzlim.cauchySeq
    exact squeeze_zero (fun _ => dist_nonneg) (fun ij => hdist ij.1 ij.2)
      (by simpa using hcz.mul_const (Real.exp (4 / m ^ 2 * T)))
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcF
  let u (t : ℝ) : ℂ := if ht : t ∈ S then f ⟨t, ht⟩ else 0
  have hu (t : ℝ) (ht : t ∈ S) : u t = f ⟨t, ht⟩ := by simp only [u, dite_eq_left ht]
  have huc : ContinuousOn u S := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact f.continuous.congr fun t => (hu t t.2).symm
  have hlim (t : ℝ) (ht : t ∈ S) : Tendsto (fun n => v n t) atTop (𝓝 (u t)) := by
    rw [hu t ht]
    exact ((continuous_eval_const ⟨t, ht⟩).tendsto f).comp hf
  have hunorm (t : ℝ) (ht : t ∈ S) : m ≤ ‖u t‖ :=
    ge_of_tendsto ((continuous_norm.tendsto _).comp (hlim t ht))
      (Eventually.of_forall fun n => hvlow n t ht)
  have hune (t : ℝ) (ht : t ∈ S) : u t ≠ 0 := norm_pos_iff.1 (hm.trans_le (hunorm t ht))
  have hsol : IsForwardSol W (x : ℂ) T u := by
    refine ⟨huc, fun t ht => ⟨hune t ht, ?_⟩⟩
    have hI : Tendsto (fun n => ∫ r in (0 : ℝ)..t, (2 : ℂ) / v n r) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, (2 : ℂ) / u r)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 / m) ?_ ?_ (intervalIntegrable_const) ?_
      · refine Eventually.of_forall fun n => ?_
        have hc : ContinuousOn (fun r => (2 : ℂ) / v n r) (Icc 0 T) :=
          continuousOn_const.div (hv n).1 (fun r hr => ((hv n).2 r hr).1)
        have hi : IntervalIntegrable (fun r => (2 : ℂ) / v n r) volume 0 t := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le ht.1]
          exact hc.mono (Icc_subset_Icc_right ht.2)
        exact (intervalIntegrable_iff.1 hi).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun r hr => ?_
        have hrS : r ∈ S := (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          (uIoc_of_le ht.1 ▸ hr)
        rw [norm_div, Complex.norm_two]
        exact div_le_div_of_nonneg_left (by norm_num) hm (hvlow n r hrS)
      · refine Eventually.of_forall fun r hr => ?_
        have hrS : r ∈ S := (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          (uIoc_of_le ht.1 ▸ hr)
        exact tendsto_const_nhds.div (hlim r hrS) (hune r hrS)
    have hrhs := (hzlim.sub (tendsto_const_nhds (x := (W t : ℂ)))).add hI
    have heq : (fun n => v n t) = fun n =>
        z n - (W t : ℂ) + ∫ r in (0 : ℝ)..t, (2 : ℂ) / v n r :=
      funext fun n => ((hv n).2 t ht).2
    rw [← heq] at hrhs
    exact tendsto_nhds_unique (hlim t ht) hrhs
  have hu_im (t : ℝ) (ht : t ∈ S) : (u t).im = 0 := by
    have himlim := (continuous_im.tendsto (u t)).comp (hlim t ht)
    have himbounds (n : ℕ) : 0 ≤ (v n t).im ∧ (v n t).im ≤ (z n).im := by
      have him := im_isForwardSol_le hW (hz n) (hv n)
      have h0 : (v n 0).im = (z n).im := by
        rw [((hv n).2 0 ⟨le_rfl, hT⟩).2]
        simp
      exact ⟨(him.2 t ht).le, (him.1 ⟨le_rfl, hT⟩ ht ht.1).trans_eq h0⟩
    have hz0 : Tendsto (fun n => (z n).im) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_im] using
        (continuous_im.tendsto (x : ℂ)).comp hzlim
    exact tendsto_nhds_unique himlim
      (squeeze_zero (fun n => (himbounds n).1) (fun n => (himbounds n).2) hz0)
  refine ⟨u, hsol, fun t ht => ⟨hu_im t ht, ?_⟩⟩
  have hu0 : u 0 = (x : ℂ) := by
    rw [(hsol.2 0 ⟨le_rfl, hT⟩).2]
    simp [hW0]
  by_contra! hn
  have hcr : ContinuousOn (fun r => (u r).re) (Icc 0 t) :=
    continuous_re.comp_continuousOn (huc.mono (Icc_subset_Icc_right ht.2))
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' ht.1 hcr
    ⟨hn, by simpa only [hu0, ofReal_re] using hx.le⟩
  have hrS : r ∈ S := Icc_subset_Icc_right ht.2 hr
  exact (hune r hrS) (Complex.ext hre (hu_im r hrS))


/-- A positive real point outside the closed hull has a positive real
forward solution through the given horizon. -/
theorem exists_real_forwardSol_of_not_mem_closure_fwdHull {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x)
    (htrace0 : trace W 0 = 0) (hcont : ContinuousOn (trace W) (Icc 0 T))
    (hunif : TendstoUniformlyOn (fun (y : ℝ) (s : ℝ) => fwdMapInv W s (y * I)) (trace W)
      (𝓝[>] 0) (Icc 0 T))
    (hgen : ∀ s ∈ Icc 0 T, ∀ q ∈ H \ fwdHull W s,
      H \ fwdHull W s = connectedComponentIn (H \ trace W '' Icc 0 s) q)
    (hxK : (x : ℂ) ∉ closure (fwdHull W T)) :
    ∃ u : ℝ → ℂ, IsForwardSol W (x : ℂ) T u ∧
      ∀ t ∈ Icc 0 T, (u t).im = 0 ∧ 0 < (u t).re := by
  have hxA : (x : ℂ) ∉ trace W '' Icc 0 T := by
    rintro ⟨s, hs, heq⟩
    rcases hs.1.eq_or_lt with hz | hspos
    · rw [← hz, htrace0] at heq
      exact hx.ne' (Complex.ofReal_eq_zero.1 heq.symm)
    have hsT : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hsK := trace_mem_closure_fwdHull hW hW0 hspos (hcont.mono hsT)
      (fun t ht => hunif.tendsto_at (hsT ht)) (fun t ht => hgen t (hsT ht))
    exact hxK (heq ▸ closure_mono (fwdHull_mono.1 hs.2) hsK)
  obtain ⟨ρ, m, hρ, hm, hnorm⟩ :=
    exists_norm_lower_fwdMap_near_real hW hW0 hT hcont hunif hxA hxK
  let a (n : ℕ) : ℝ := ρ / ((n : ℝ) + 2)
  let z (n : ℕ) : ℂ := (x : ℂ) + (a n : ℂ) * I
  have ha (n : ℕ) : 0 < a n ∧ a n < ρ := by
    refine ⟨by dsimp [a]; positivity, ?_⟩
    dsimp only [a]
    exact div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hz (n : ℕ) : z n ∈ ball (x : ℂ) ρ ∩ H := by
    constructor
    · rw [mem_ball, dist_eq_norm]
      have heq : z n - (x : ℂ) = (a n : ℂ) * I := by dsimp [z]; ring
      rw [heq, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (ha n).1]
      exact (ha n).2
    · change 0 < (z n).im
      simpa only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
        mul_zero, mul_one, add_zero, zero_add] using (ha n).1
  have halim : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hzlim : Tendsto z atTop (𝓝 (x : ℂ)) := by
    have h := (tendsto_const_nhds (x := (x : ℂ))).add
      (((continuous_ofReal.tendsto 0).comp halim).mul (tendsto_const_nhds (x := I)))
    simpa [z, Function.comp_def] using h
  exact exists_real_forwardSol_of_forwardMap_norm_lower hW hW0 hT hx hm z
    (fun n => (hz n).2) hzlim (fun n => (hnorm (z n) (hz n) T ⟨hT, le_rfl⟩).1)
    (fun n t ht => (hnorm (z n) (hz n) t ht).2)

end QuantumZipper.Thm18Asm.LWFar
