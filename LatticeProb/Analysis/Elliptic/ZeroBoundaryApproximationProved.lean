import LatticeProb.External.GilbargTrudingerSobolev
import LatticeProb.Analysis.Elliptic.ZeroBoundarySupport
import LatticeProb.Analysis.Elliptic.ShrinkProfile
import LatticeProb.Analysis.Elliptic.WeakCutoff
import LatticeProb.Analysis.Elliptic.MollifyWeak
import LatticeProb.Analysis.Elliptic.ChainClosure

/-!
# Functions vanishing continuously on the boundary belong to `W^{1,2}_0`

Proof of `LatticeProb.External.GilbargTrudingerZeroBoundaryApproximation`, the statement of
Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Springer 1983,
§7.5, p. 154: functions of `W^{1,p}(Ω)` that vanish continuously on `∂Ω` belong to `W^{1,p}_0(Ω)`,
since they can be approximated by functions with compact support. Here `p = 2`.

## The argument

Let `θ` be a smooth profile, `0` on `[-1, 1]` and `1` off `(-2, 2)`, and `G_ε(t) = t θ(t / ε)`.

1. The set `K_ε = {x ∈ closure U : ε ≤ |u x|}` is compact and contained in `U`
   (`superlevel_compact`). Let `χ` be a smooth cut-off equal to `1` near `K_ε` with compact support
   in `U` (`exists_cutoff_nhds_one`). Then `χ v` has weak gradient `∇χ v₀ + χ ∇v` (weak product
   rule, `exists_cutoff_product`), and compact support, so it lies in the closure of the graphs of
   the test functions (`mem_closure_graph_of_compact_support`: Theorem 7.4 and the remark on
   p. 154, by mollification, Lemmas 7.2 and 7.3).
2. The chain rule inside the closure (`chain_mem_closure`, Lemma 7.5, §7.4, p. 151) shows that
   `(G_ε(χ v₀), G_ε'(χ v₀) ∇(χ v))` lies in the closure. It equals `(G_ε(v₀), G_ε'(v₀) ∇v)`
   almost everywhere, because `v₀ = u` almost everywhere, `χ = 1` and `∇χ = 0` near `K_ε`, and
   `G_ε` and `G_ε'` vanish on `(-ε, ε)` (`shrink_mem_closure`).
3. As `ε → 0`, `(G_ε(v₀), G_ε'(v₀) ∇v)` converges in `H¹` to `(v₀, 1_{v₀ ≠ 0} ∇v)` by dominated
   convergence. The closure is closed and its elements satisfy the weak-derivative identity, so
   `∇v = 1_{v₀ ≠ 0} ∇v` almost everywhere by uniqueness of weak derivatives
   (this is Lemma 7.7, §7.4, p. 152: `Du = 0` almost everywhere on `{u = 0}`), and the limit is `v`.
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {U : Set (Fin d → ℝ)}

/-- `|a - b| ≤ |a| + |b|`. -/
theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [abs_nonneg a, abs_nonneg b, le_abs_self a, neg_abs_le a,
    le_abs_self b, neg_abs_le b]

/-- The coordinate derivative of a function that equals `1` near `x` vanishes at `x`. -/
theorem partialDeriv_eq_zero_of_eventually_eq_one {χ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (h : χ =ᶠ[nhds x] fun _ => (1 : ℝ)) (i : Fin d) : partialDeriv i χ x = 0 := by
  simp [partialDeriv, h.fderiv_eq]

/-- **The truncation at level `ε` lies in the zero-boundary closure.** -/
theorem shrink_mem_closure (hU : IsOpen U) (hb : Bornology.IsBounded U) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ01 : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : ∀ s, |s| ≤ 1 → θ s = 0) (hθ1 : ∀ s, 2 ≤ |s| → θ s = 1) (v : H1Product U)
    (hweak : ∀ (ψ : TestFunction U) (i : Fin d),
      (∫ x in U, v 0 x * (ψ.deriv i).val x) = -(∫ x in U, v i.succ x * ψ.val x))
    (u : (Fin d → ℝ) → ℝ) (hu : ContinuousOn u (closure U))
    (hz : Set.EqOn u (fun _ => 0) (frontier U))
    (hvu : ∀ᵐ x ∂volume.restrict U, v 0 x = u x) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : H1Product U, w ∈ closure (Set.range (TestFunction.graph (U := U))) ∧
      (∀ᵐ x ∂volume.restrict U, w 0 x = shrink θ ε (v 0 x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict U,
        w i.succ x = deriv (shrink θ ε) (v 0 x) * v i.succ x) := by
  obtain ⟨hKc, hKU⟩ := superlevel_compact hU hb u hu hz ε hε
  obtain ⟨χ, hχ01, V, hVo, hKV, hV1⟩ := exists_cutoff_nhds_one hKc hU hKU
  obtain ⟨w1, hw10, hw1i, hw1w⟩ := exists_cutoff_product v hweak χ
  have hd0 : ∀ (i : Fin d) x, x ∉ tsupport χ.val → (χ.deriv i).val x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_apply_subset ℝ _ h))
  have hdV : ∀ (i : Fin d) x, x ∈ V → (χ.deriv i).val x = 0 := fun i x hx =>
    partialDeriv_eq_zero_of_eventually_eq_one
      (Filter.eventually_of_mem (hVo.mem_nhds hx) hV1) i
  -- the product `χ v` lies in the closure
  have hw1cl : w1 ∈ closure (Set.range (TestFunction.graph (U := U))) := by
    refine mem_closure_graph_of_compact_support hU χ.compact χ.supported w1 ?_ ?_ hw1w
    · filter_upwards [hw10] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
    · intro i
      filter_upwards [hw1i i] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, hd0 i x hxK, zero_mul, zero_mul, zero_add]
  -- the target element
  obtain ⟨C, hC⟩ := exists_abs_deriv_shrink_le hθ hθ1 hθ01
  have hCε := hC ε hε
  have hsmooth := contDiff_shrink hθ ε
  have hderivc : Continuous (deriv (shrink θ ε)) :=
    ((hsmooth.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 (shrink θ ε)).continuous_deriv le_rfl)
  have hmem0 : MemLp (fun x => shrink θ ε (v 0 x)) 2 (volume.restrict U) :=
    (Lp.memLp (v 0)).of_le_mul (c := C)
      (hsmooth.continuous.comp_aestronglyMeasurable (Lp.memLp (v 0)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_shrink_le hθ hCε _)
  have hmemi : ∀ i : Fin d, MemLp (fun x => deriv (shrink θ ε) (v 0 x) * v i.succ x) 2
      (volume.restrict U) := fun i =>
    (Lp.memLp (v i.succ)).of_le_mul (c := C)
      ((hderivc.comp_aestronglyMeasurable (Lp.memLp (v 0)).aestronglyMeasurable).mul
        (Lp.memLp (v i.succ)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCε _) (norm_nonneg _))
  have hw0 := mkH1_zero_ae _ _ hmem0 hmemi
  have hwi := mkH1_succ_ae _ _ hmem0 hmemi
  -- the key pointwise identities
  have key : ∀ x, x ∈ U → v 0 x = u x →
      shrink θ ε (χ.val x * v 0 x) = shrink θ ε (v 0 x) ∧
      ∀ (i : Fin d) (a : ℝ), deriv (shrink θ ε) (χ.val x * v 0 x) *
        ((χ.deriv i).val x * v 0 x + χ.val x * a) = deriv (shrink θ ε) (v 0 x) * a := by
    intro x hxU hxu
    by_cases hx : ε ≤ |u x|
    · have hxK : x ∈ {x ∈ closure U | ε ≤ |u x|} := ⟨subset_closure hxU, hx⟩
      have hxV := hKV hxK
      have h1 : χ.val x = 1 := hV1 x hxV
      refine ⟨by rw [h1, one_mul], fun i a => ?_⟩
      rw [h1, hdV i x hxV]
      simp
    · have hx' : |u x| < ε := not_le.mp hx
      have hv : |v 0 x| < ε := by rwa [hxu]
      have hχv : |χ.val x * v 0 x| < ε := by
        rw [abs_mul, abs_of_nonneg (hχ01 x).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2) hv
      obtain ⟨e1, e2⟩ := shrink_eq_zero_of_abs_lt hθ hθ0 hε hχv
      obtain ⟨e3, e4⟩ := shrink_eq_zero_of_abs_lt hθ hθ0 hε hv
      refine ⟨by rw [e1, e3], fun i a => ?_⟩
      rw [e2, e4]
      simp
  refine ⟨mkH1 _ _ hmem0 hmemi, ?_, hw0, hwi⟩
  refine chain_mem_closure hsmooth (shrink_zero θ ε) hCε hw1cl ?_ ?_
  · filter_upwards [hw0, hw10, hvu, ae_restrict_mem hU.measurableSet] with x h1 h2 h3 h4
    rw [h1, h2, (key x h4 h3).1]
  · intro i
    filter_upwards [hwi i, hw10, hw1i i, hvu, ae_restrict_mem hU.measurableSet] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, (key x h5 h4).2 i (v i.succ x)]

/-- **Functions vanishing continuously on the boundary belong to `W^{1,2}_0`**
(Gilbarg–Trudinger, 2nd ed., §7.5, p. 154). -/
theorem _root_.LatticeProb.External.gilbargTrudingerZeroBoundaryApproximation_holds :
    LatticeProb.External.GilbargTrudingerZeroBoundaryApproximation := by
  intro d _ U hU _ hb v hweak u hu hz hvu
  obtain ⟨θ, hθ, hθ01, hθ0, hθ1⟩ := exists_shrink_profile
  obtain ⟨C, hC⟩ := exists_abs_deriv_shrink_le hθ hθ1 hθ01
  have hεpos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  choose w hwcl hw0 hwi using fun n : ℕ =>
    shrink_mem_closure hU hb hθ hθ01 hθ0 hθ1 v hweak u hu hz hvu (hεpos n)
  have hεt : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the candidate limit
  have hA : MeasurableSet {x | v 0 x ≠ 0} :=
    (Lp.stronglyMeasurable (v 0)).measurable (measurableSet_singleton (0 : ℝ)).compl
  have hz0 : MemLp (fun x => v 0 x) 2 (volume.restrict U) := Lp.memLp (v 0)
  have hzi : ∀ i : Fin d, MemLp ({x | v 0 x ≠ 0}.indicator fun x => v i.succ x) 2
      (volume.restrict U) := fun i =>
    (Lp.memLp (v i.succ)).of_le_mul (c := 1)
      ((Lp.memLp (v i.succ)).aestronglyMeasurable.indicator hA)
      (ae_of_all _ fun x => by
        rw [one_mul]
        exact norm_indicator_le_norm_self _ _)
  have hz0ae := mkH1_zero_ae _ _ hz0 hzi
  have hziae := mkH1_succ_ae _ _ hz0 hzi
  set z : H1Product U := mkH1 _ _ hz0 hzi with hzdef
  have hVfin : volume U < ⊤ := hb.measure_lt_top
  have : Fact (volume U < ⊤) := ⟨hVfin⟩
  have hlim : Tendsto w atTop (nhds z) := by
    refine tendsto_h1_of_integrals ?_ fun i => ?_
    · -- the function coordinate converges uniformly
      have hbd : Tendsto (fun n : ℕ => (2 * ((1 : ℝ) / ((n : ℝ) + 1))) ^ 2 * volume.real U)
          atTop (nhds 0) := by
        have := (((hεt.const_mul 2).pow 2).mul_const (volume.real U))
        simpa using this
      refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hbd
      calc (∫ x in U, (w n 0 x - z 0 x) ^ 2)
          ≤ ∫ x in U, (2 * ((1 : ℝ) / ((n : ℝ) + 1))) ^ 2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
              (integrable_const _) ?_
            filter_upwards [hw0 n, hz0ae] with x h1 h2
            rw [h1, h2]
            have := abs_shrink_sub_le hθ01 hθ1 (hεpos n) (v 0 x)
            have h3 := abs_le.1 this
            nlinarith [h3.1, h3.2]
        _ = (2 * ((1 : ℝ) / ((n : ℝ) + 1))) ^ 2 * volume.real U := by
            rw [setIntegral_const, smul_eq_mul]
            ring
    · -- the derivative coordinates converge by dominated convergence
      have hvi : MemLp (v i.succ) 2 (volume.restrict U) := Lp.memLp (v i.succ)
      have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (fun x =>
          (deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) * v i.succ x -
            {x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x) ^ 2) (volume.restrict U) := fun n => by
        have hc : Continuous (deriv (shrink θ (1 / ((n : ℝ) + 1)))) :=
          ((contDiff_shrink hθ _).of_le (by exact_mod_cast le_top) :
            ContDiff ℝ 1 _).continuous_deriv le_rfl
        exact (continuous_pow 2).comp_aestronglyMeasurable
          (((hc.comp_aestronglyMeasurable (Lp.memLp (v 0)).aestronglyMeasurable).mul
            hvi.aestronglyMeasurable).sub ((hzi i).aestronglyMeasurable))
      have hDCT := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
        (F := fun n x => (deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) * v i.succ x -
          {x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x) ^ 2)
        (f := fun _ => (0 : ℝ)) (fun x => (C + 1) ^ 2 * v i.succ x ^ 2) hmeas_n
        (hvi.integrable_sq.const_mul _)
        (fun n => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := hC _ (hεpos n) (v 0 x)
          have h2 : |{x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x| ≤ |v i.succ x| := by
            by_cases hx : x ∈ {x | v 0 x ≠ 0}
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]; simp
          have h3 : |deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) * v i.succ x -
              {x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x| ≤ (C + 1) * |v i.succ x| := by
            calc _ ≤ |deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) * v i.succ x| +
                  |{x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x| := abs_sub_le_add_abs _ _
              _ ≤ C * |v i.succ x| + |v i.succ x| := by
                  rw [abs_mul]
                  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
              _ = (C + 1) * |v i.succ x| := by ring
          calc _ = |deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) * v i.succ x -
                  {x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x| ^ 2 := (sq_abs _).symm
            _ ≤ ((C + 1) * |v i.succ x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
            _ = (C + 1) ^ 2 * v i.succ x ^ 2 := by rw [mul_pow, sq_abs])
        (by
          refine ae_of_all _ fun x => ?_
          by_cases hx : v 0 x = 0
          · have hxn : x ∉ {x | v 0 x ≠ 0} := fun h => h hx
            refine tendsto_const_nhds.congr (fun n => ?_)
            have hz' := (shrink_eq_zero_of_abs_lt hθ hθ0 (hεpos n) (t := 0)
              (by rw [abs_zero]; exact hεpos n)).2
            rw [hx, hz', Set.indicator_of_notMem hxn]
            simp
          · have hxm : x ∈ {x | v 0 x ≠ 0} := hx
            have hpos : 0 < |v 0 x| / 2 := by positivity
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hεt.eventually (gt_mem_nhds hpos)] with n hn
            have h1 : deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) = 1 :=
              deriv_shrink_eq_one hθ hθ1 (hεpos n) (by linarith)
            rw [h1, Set.indicator_of_mem hxm]
            simp)
      have hDCT' : Tendsto (fun n : ℕ => ∫ x, (deriv (shrink θ (1 / ((n : ℝ) + 1))) (v 0 x) *
          v i.succ x - {x | v 0 x ≠ 0}.indicator (fun x => v i.succ x) x) ^ 2
          ∂(volume.restrict U)) atTop (nhds 0) := by simpa using hDCT
      refine hDCT'.congr (fun n => ?_)
      apply integral_congr_ae
      filter_upwards [hwi n i, hziae i] with x h1 h2
      rw [h1, h2]
  have hzcl : z ∈ closure (Set.range (TestFunction.graph (U := U))) := by
    have := mem_closure_of_tendsto hlim (Eventually.of_forall hwcl)
    rwa [closure_closure] at this
  have hzv : z = v := by
    apply PiLp.ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Lp.ext (by filter_upwards [hz0ae] with x hx; exact hx)
    · refine Lp.ext (ae_eq_of_forall_test_integral_eq hU hb (fun ψ => ?_))
      have h1 := distributional_derivative (⟨z, hzcl⟩ : H10 U) ψ i
      have h2 := hweak ψ i
      have h3 : (∫ x in U, z 0 x * (ψ.deriv i).val x) = ∫ x in U, v 0 x * (ψ.deriv i).val x :=
        integral_congr_ae (by filter_upwards [hz0ae] with x hx; rw [hx])
      change (∫ x in U, z 0 x * (ψ.deriv i).val x) = -(∫ x in U, z i.succ x * ψ.val x) at h1
      linarith
  rw [← hzv]
  exact hzcl

end LatticeProb.Elliptic.WeakDirichlet
