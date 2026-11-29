import LatticeProb.Analysis.Elliptic.WeakCutoff

/-!
# The chain rule inside the zero-boundary closure

If `G` is smooth with `G 0 = 0` and bounded derivative, composition with `G` sends the graph of a
test function to the graph of the test function `G ∘ φ`, and it is continuous for the `H¹` norm
in the sense that `(a, b) ↦ (G ∘ a, G'(a) b)` maps `H¹`-convergent sequences of graphs to
`H¹`-convergent sequences. Hence it maps the closure of the graphs into itself. This is the
chain rule (Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed.,
Springer 1983, §7.4, p. 151, Lemma 7.5: `f ∈ C¹(ℝ)`, `f' ∈ L^∞(ℝ)`, `u ∈ W¹(Ω)` give
`D(f ∘ u) = f'(u) Du`) for elements of `W¹₀`, proved by the same approximation by smooth
functions.
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

variable {d : ℕ} {U : Set (Fin d → ℝ)}

/-- Composition of a test function with a smooth function vanishing at `0` is a test function. -/
noncomputable def TestFunction.chain {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0)
    (φ : TestFunction U) : TestFunction U where
  val := fun x => G (φ.val x)
  smooth := hG.comp φ.smooth
  compact := φ.compact.comp_left hG0
  supported := (tsupport_comp_subset hG0 φ.val).trans φ.supported

/-- The chain rule for test functions. -/
theorem TestFunction.chain_deriv_val {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0)
    (φ : TestFunction U) (i : Fin d) (x : Fin d → ℝ) :
    ((φ.chain hG hG0).deriv i).val x = _root_.deriv G (φ.val x) * (φ.deriv i).val x := by
  have hφd : HasFDerivAt φ.val (fderiv ℝ φ.val x) x :=
    (φ.smooth.differentiable (by simp) x).hasFDerivAt
  have h1 := (hG.differentiable (by simp) (φ.val x)).hasDerivAt.comp_hasFDerivAt x hφd
  have h2 : fderiv ℝ (fun y => G (φ.val y)) x =
      _root_.deriv G (φ.val x) • fderiv ℝ φ.val x := h1.fderiv
  show partialDeriv i (fun y => G (φ.val y)) x =
    _root_.deriv G (φ.val x) * partialDeriv i φ.val x
  unfold partialDeriv
  rw [h2]
  simp

/-- The `L²(μ)` norm squared as the integral of the square. -/
theorem norm_sq_Lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, (F x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change F x * F x = F x ^ 2
    ring

/-- A subsequence of an `L²`-convergent sequence converges almost everywhere along a further
subsequence. -/
theorem exists_ae_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : ℕ → Lp ℝ 2 μ}
    {A' : Lp ℝ 2 μ} (h : Tendsto A atTop (𝓝 A')) :
    ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun k => A (ns (ms k)) x) atTop (𝓝 (A' x)) := by
  intro ns hns
  have h1 := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' A A').1 h).comp hns
  have h2 : TendstoInMeasure μ (fun k => ⇑(A (ns k))) atTop ⇑A' :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h1
  obtain ⟨ms, -, hms⟩ := h2.exists_seq_tendsto_ae
  exact ⟨ms, hms⟩

/-- **Convergence of `g(aₙ) bₙ`**: if `aₙ → a` along almost-everywhere subsequences, `bₙ → b` in `L²`
and `g` is continuous and bounded, then `g(aₙ) bₙ → g(a) b` in `L²`. -/
theorem tendsto_integral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℝ → ℝ}
    (hgc : Continuous g) {C : ℝ} (hC : ∀ t, |g t| ≤ C) {a : ℕ → α → ℝ} {a' : α → ℝ}
    {b : ℕ → α → ℝ} {b' : α → ℝ} (ha_meas : ∀ n, AEStronglyMeasurable (a n) μ)
    (ha'_meas : AEStronglyMeasurable a' μ) (hb_mem : ∀ n, MemLp (b n) 2 μ)
    (hb'_mem : MemLp b' 2 μ)
    (ha : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, ∀ᵐ x ∂μ, Tendsto (fun k => a (ns (ms k)) x) atTop (𝓝 (a' x)))
    (hb : Tendsto (fun n => ∫ x, (b n x - b' x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (g (a n x) * b n x - g (a' x) * b' x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hB : ∀ n, Integrable (fun x => (b n x - b' x) ^ 2) μ := fun n =>
    ((hb_mem n).sub hb'_mem).integrable_sq
  have hsq : ∀ t, g t ^ 2 ≤ C ^ 2 := fun t => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2
  have hFmeas : ∀ n, AEStronglyMeasurable (fun x => ((g (a n x) - g (a' x)) * b' x) ^ 2) μ :=
    fun n => (continuous_pow 2).comp_aestronglyMeasurable
      (((hgc.comp_aestronglyMeasurable (ha_meas n)).sub
        (hgc.comp_aestronglyMeasurable ha'_meas)).mul hb'_mem.aestronglyMeasurable)
  have hFbound : ∀ n x, ((g (a n x) - g (a' x)) * b' x) ^ 2 ≤ (2 * C) ^ 2 * b' x ^ 2 := by
    intro n x
    have h1 : |g (a n x) - g (a' x)| ≤ 2 * C := by
      have e1 := abs_le.1 (hC (a n x))
      have e2 := abs_le.1 (hC (a' x))
      exact abs_le.2 ⟨by linarith [e1.1, e1.2, e2.1, e2.2], by linarith [e1.1, e1.2, e2.1, e2.2]⟩
    rw [mul_pow]
    have h2 : (g (a n x) - g (a' x)) ^ 2 ≤ (2 * C) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hFint : ∀ n, Integrable (fun x => ((g (a n x) - g (a' x)) * b' x) ^ 2) μ := fun n =>
    (hb'_mem.integrable_sq.const_mul ((2 * C) ^ 2)).mono' (hFmeas n)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hFbound n x)
  have hJ : Tendsto (fun n => ∫ x, ((g (a n x) - g (a' x)) * b' x) ^ 2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hms⟩ := ha ns hns
    refine ⟨ms, ?_⟩
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => ((g (a (ns (ms k)) x) - g (a' x)) * b' x) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun x => (2 * C) ^ 2 * b' x ^ 2)
      (fun k => hFmeas _) (hb'_mem.integrable_sq.const_mul _)
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hFbound _ x)
      (by
        filter_upwards [hms] with x hx
        have h1 : Tendsto (fun k => g (a (ns (ms k)) x)) atTop (𝓝 (g (a' x))) :=
          (hgc.tendsto _).comp hx
        have h2 := ((h1.sub_const (g (a' x))).mul_const (b' x)).pow 2
        simpa using h2)
    simpa using this
  have hbound : ∀ n, ∫ x, (g (a n x) * b n x - g (a' x) * b' x) ^ 2 ∂μ ≤
      2 * C ^ 2 * (∫ x, (b n x - b' x) ^ 2 ∂μ) +
        2 * ∫ x, ((g (a n x) - g (a' x)) * b' x) ^ 2 ∂μ := by
    intro n
    have hpt : ∀ x, (g (a n x) * b n x - g (a' x) * b' x) ^ 2 ≤
        2 * C ^ 2 * (b n x - b' x) ^ 2 + 2 * ((g (a n x) - g (a' x)) * b' x) ^ 2 := by
      intro x
      have h1 : (g (a n x) * (b n x - b' x)) ^ 2 ≤ C ^ 2 * (b n x - b' x) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hsq _) (sq_nonneg _)
      nlinarith [sq_nonneg (g (a n x) * (b n x - b' x) - (g (a n x) - g (a' x)) * b' x)]
    have hint : Integrable (fun x => 2 * C ^ 2 * (b n x - b' x) ^ 2 +
        2 * ((g (a n x) - g (a' x)) * b' x) ^ 2) μ :=
      ((hB n).const_mul _).add ((hFint n).const_mul _)
    calc ∫ x, (g (a n x) * b n x - g (a' x) * b' x) ^ 2 ∂μ
        ≤ ∫ x, (2 * C ^ 2 * (b n x - b' x) ^ 2 + 2 * ((g (a n x) - g (a' x)) * b' x) ^ 2) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint (ae_of_all _ hpt)
      _ = 2 * C ^ 2 * (∫ x, (b n x - b' x) ^ 2 ∂μ) +
          2 * ∫ x, ((g (a n x) - g (a' x)) * b' x) ^ 2 ∂μ := by
          rw [integral_add ((hB n).const_mul _) ((hFint n).const_mul _), integral_const_mul,
            integral_const_mul]
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hbound ?_
  have := (hb.const_mul (2 * C ^ 2)).add (hJ.const_mul 2)
  simpa using this

/-- **The chain rule inside the zero-boundary closure.** Let `G` be smooth with `G 0 = 0` and bounded
derivative. If `v` lies in the closure of the graphs of test functions and `w` has coordinates
`G ∘ v₀` and `G'(v₀) vᵢ` almost everywhere, then `w` lies in the closure as well
(Gilbarg–Trudinger, 2nd ed., §7.4, p. 151, Lemma 7.5). -/
theorem chain_mem_closure {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG0 : G 0 = 0) {C : ℝ}
    (hC : ∀ t, |deriv G t| ≤ C) {v w : H1Product U}
    (hv : v ∈ closure (Set.range (TestFunction.graph (U := U))))
    (h0 : ∀ᵐ x ∂volume.restrict U, w 0 x = G (v 0 x))
    (hi : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict U, w i.succ x = deriv G (v 0 x) * v i.succ x) :
    w ∈ closure (Set.range (TestFunction.graph (U := U))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hlip : LipschitzWith (Real.toNNReal C) G :=
    lipschitzWith_of_nnnorm_deriv_le hGd (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0, Real.norm_eq_abs]
      exact hC x)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
  have hGc : Continuous (deriv G) := hG1.continuous_deriv le_rfl
  rw [mem_closure_iff_seq_limit] at hv
  obtain ⟨x, hx, hxlim⟩ := hv
  have hx' : ∀ n, ∃ φ : TestFunction U, φ.graph = x n := hx
  choose φ hφ using hx'
  have hgraph : x = fun n => (φ n).graph := funext fun n => (hφ n).symm
  rw [hgraph] at hxlim
  -- coordinates of the approximating graphs
  have hA : Tendsto (fun n => (φ n).graph 0) atTop (𝓝 (v 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hxlim
  have hsq0 := tendsto_coord_integrals hxlim 0
  have hsqi := fun i : Fin d => tendsto_coord_integrals hxlim i.succ
  -- the graphs of the composed test functions
  have hlim : Tendsto (fun n => ((φ n).chain hG hG0).graph) atTop (𝓝 w) := by
    refine tendsto_h1_of_integrals ?_ fun i => ?_
    · have hg0 : Tendsto (fun n => (Real.toNNReal C : ℝ) ^ 2 *
          ∫ x in U, ((φ n).graph 0 x - v 0 x) ^ 2) atTop (𝓝 0) := by
        simpa using hsq0.const_mul ((Real.toNNReal C : ℝ) ^ 2)
      refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hg0
      have hint : Integrable (fun x => ((φ n).graph 0 x - v 0 x) ^ 2) (volume.restrict U) :=
        ((Lp.memLp ((φ n).graph 0)).sub (Lp.memLp (v 0))).integrable_sq
      calc (∫ x in U, ((((φ n).chain hG hG0).graph) 0 x - w 0 x) ^ 2)
          = ∫ x in U, (G ((φ n).graph 0 x) - G (v 0 x)) ^ 2 := by
            apply integral_congr_ae
            filter_upwards [((φ n).chain hG hG0).graph_zero_ae, (φ n).graph_zero_ae, h0]
              with y h1 h2 h3
            rw [h1, h3, h2]
            rfl
        _ ≤ ∫ x in U, (Real.toNNReal C : ℝ) ^ 2 * ((φ n).graph 0 x - v 0 x) ^ 2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
              (hint.const_mul _) (ae_of_all _ fun y => ?_)
            have := hlip.dist_le_mul ((φ n).graph 0 y) (v 0 y)
            rw [Real.dist_eq, Real.dist_eq] at this
            calc (G ((φ n).graph 0 y) - G (v 0 y)) ^ 2
                = |G ((φ n).graph 0 y) - G (v 0 y)| ^ 2 := (sq_abs _).symm
              _ ≤ ((Real.toNNReal C : ℝ) * |(φ n).graph 0 y - v 0 y|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) this 2
              _ = _ := by rw [mul_pow, sq_abs]
        _ = (Real.toNNReal C : ℝ) ^ 2 * ∫ x in U, ((φ n).graph 0 x - v 0 x) ^ 2 :=
            integral_const_mul _ _
    · have hAi : Tendsto (fun n => (φ n).graph i.succ) atTop (𝓝 (v i.succ)) :=
        ((PiLp.continuous_apply 2 _ i.succ).tendsto v).comp hxlim
      have hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
          ∃ ms : ℕ → ℕ, ∀ᵐ x ∂volume.restrict U,
            Tendsto (fun k => (φ (ns (ms k))).graph 0 x) atTop (𝓝 (v 0 x)) :=
        exists_ae_subseq (μ := volume.restrict U) (A := fun n => (φ n).graph 0) (A' := v 0) hA
      have hmain : Tendsto (fun n => ∫ x in U, (deriv G ((φ n).graph 0 x) *
          (φ n).graph i.succ x - deriv G (v 0 x) * v i.succ x) ^ 2) atTop (𝓝 0) :=
        tendsto_integral_sq_mul (μ := volume.restrict U) (g := deriv G) hGc hC
          (a := fun n => ⇑((φ n).graph 0)) (a' := ⇑(v 0))
          (b := fun n => ⇑((φ n).graph i.succ)) (b' := ⇑(v i.succ))
          (fun n => (Lp.memLp ((φ n).graph 0)).aestronglyMeasurable)
          (Lp.memLp (v 0)).aestronglyMeasurable
          (fun n => Lp.memLp ((φ n).graph i.succ)) (Lp.memLp (v i.succ)) hsub (hsqi i)
      refine hmain.congr' (Eventually.of_forall fun n => ?_)
      apply integral_congr_ae
      filter_upwards [((φ n).chain hG hG0).graph_succ_ae i, (φ n).graph_zero_ae,
        (φ n).graph_succ_ae i, hi i] with y h1 h2 h3 h4
      rw [h1, h4, TestFunction.chain_deriv_val, h2, h3]
  exact mem_closure_of_tendsto hlim
    (Eventually.of_forall fun n => Set.mem_range_self ((φ n).chain hG hG0))

end LatticeProb.Elliptic.WeakDirichlet
