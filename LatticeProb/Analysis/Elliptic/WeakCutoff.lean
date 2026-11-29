import LatticeProb.Analysis.Elliptic.WeakDirichlet

/-!
# Cut-offs, products and uniqueness for weak derivatives

Elements of `H1Product U` carry a function and its weak coordinate derivatives. This file proves
three elementary facts used in the approximation of a function vanishing on the boundary by
functions with compact support (Gilbarg–Trudinger, *Elliptic Partial Differential Equations of
Second Order*, 2nd ed., Springer 1983, §7.5, p. 154):

* a smooth cut-off that equals `1` near a compact subset of an open set;
* the product of an element with a test function has the weak derivative given by the Leibniz rule
  (the weak product rule of §7.1, p. 146);
* a function of `L²(U)` whose integral against every test function vanishes is zero almost
  everywhere in `U` (uniqueness of weak derivatives, §7.1, p. 146).
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open MeasureTheory
open scoped Topology ContDiff

variable {d : ℕ} {U : Set (Fin d → ℝ)}

/-- The product of two test functions is a test function. -/
def TestFunction.mul (φ ψ : TestFunction U) : TestFunction U where
  val := fun x => φ.val x * ψ.val x
  smooth := φ.smooth.mul ψ.smooth
  compact := ψ.compact.mul_left
  supported := (tsupport_mul_subset_right).trans ψ.supported

/-- Leibniz rule for the coordinate derivatives of a product of smooth functions. -/
theorem partialDeriv_mul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y => f y * g y) x = f x * partialDeriv i g x + g x * partialDeriv i f x := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  simp only [partialDeriv]
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hfd.hasFDerivAt.mul hgd.hasFDerivAt
  rw [h.fderiv]
  simp

/-- A test function times an `L²` function is in `L²`. -/
theorem TestFunction.memLp_mul {μ : Measure (Fin d → ℝ)} (φ : TestFunction U)
    (a : Lp ℝ 2 μ) : MemLp (fun x => φ.val x * a x) 2 μ := by
  obtain ⟨B, hB⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  refine (Lp.memLp a).of_le_mul (c := B)
    (φ.smooth.continuous.aestronglyMeasurable.mul (Lp.memLp a).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- The element of `H1Product U` with the given function and coordinate derivatives. -/
noncomputable def mkH1 (f : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict U)) :
    H1Product U :=
  WithLp.toLp 2 (Fin.cons (hf.toLp f) (fun i => (hg i).toLp (g i)))

/-- The function coordinate of `mkH1`. -/
theorem mkH1_zero_ae (f : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict U)) :
    ∀ᵐ x ∂volume.restrict U, (mkH1 f g hf hg) 0 x = f x :=
  hf.coeFn_toLp

/-- The derivative coordinates of `mkH1`. -/
theorem mkH1_succ_ae (f : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (i : Fin d) :
    ∀ᵐ x ∂volume.restrict U, (mkH1 f g hf hg) i.succ x = g i x :=
  (hg i).coeFn_toLp

/-- A smooth cut-off equal to `1` near a compact subset of an open set, with values in `[0, 1]`
and compact support inside the open set. -/
theorem exists_cutoff_nhds_one {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : TestFunction U, (∀ x, χ.val x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ V : Set (Fin d → ℝ), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ.val x = 1 := by
  obtain ⟨δ, hδpos, hδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKt : K ⊆ Metric.thickening δ K := fun x hx =>
    Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_self]; exact hδpos⟩
  obtain ⟨f, h1, h0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := modelWithCornersSelf ℝ (Fin d → ℝ)) (n := ⊤) (t := Metric.thickening δ K)
    hK.isClosed (by rwa [Metric.isOpen_thickening.interior_eq])
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (f : (Fin d → ℝ) → ℝ) :=
    contMDiff_iff_contDiff.mp f.contMDiff
  have hsupp : Function.support (f : (Fin d → ℝ) → ℝ) ⊆ Metric.thickening δ K := by
    intro x hx
    by_contra hxt
    exact hx (h0 x hxt)
  have htsupp : tsupport (f : (Fin d → ℝ) → ℝ) ⊆ Metric.cthickening δ K :=
    closure_minimal (hsupp.trans (Metric.thickening_subset_cthickening δ K))
      Metric.isClosed_cthickening
  have hcs : HasCompactSupport (f : (Fin d → ℝ) → ℝ) :=
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) htsupp
  obtain ⟨V, hV, hKV, hVs⟩ := mem_nhdsSet_iff_exists.1 h1
  refine ⟨⟨f, hcont, hcs, htsupp.trans hδ⟩, hf, V, hV, hKV, fun x hx => ?_⟩
  simpa using hVs hx

/-- **Weak product rule.** If `v` has weak coordinate derivatives against the test functions, then
`χ v` has the weak derivatives given by the Leibniz rule, for every test function `χ`. -/
theorem exists_cutoff_product (v : H1Product U)
    (hweak : ∀ (ψ : TestFunction U) (i : Fin d),
      (∫ x in U, v 0 x * (ψ.deriv i).val x) = -(∫ x in U, v i.succ x * ψ.val x))
    (χ : TestFunction U) :
    ∃ w : H1Product U,
      (∀ᵐ x ∂volume.restrict U, w 0 x = χ.val x * v 0 x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict U,
        w i.succ x = (χ.deriv i).val x * v 0 x + χ.val x * v i.succ x) ∧
      (∀ (ψ : TestFunction U) (i : Fin d),
        (∫ x in U, w 0 x * (ψ.deriv i).val x) = -(∫ x in U, w i.succ x * ψ.val x)) := by
  have hw0 : MemLp (fun x => χ.val x * v 0 x) 2 (volume.restrict U) := χ.memLp_mul (v 0)
  have hwi : ∀ i : Fin d, MemLp (fun x => (χ.deriv i).val x * v 0 x + χ.val x * v i.succ x) 2
      (volume.restrict U) := fun i => ((χ.deriv i).memLp_mul (v 0)).add (χ.memLp_mul (v i.succ))
  refine ⟨mkH1 _ _ hw0 hwi, mkH1_zero_ae _ _ hw0 hwi, mkH1_succ_ae _ _ hw0 hwi, ?_⟩
  intro ψ i
  have e0 : (∫ x in U, mkH1 _ _ hw0 hwi 0 x * (ψ.deriv i).val x) =
      ∫ x in U, v 0 x * (χ.val x * (ψ.deriv i).val x) := by
    apply integral_congr_ae
    filter_upwards [mkH1_zero_ae _ _ hw0 hwi] with x hx
    rw [hx]
    ring
  have int1 : Integrable (fun x => v 0 x * ((χ.deriv i).val x * ψ.val x)) (volume.restrict U) :=
    integrable_mul_test (v 0) ((χ.deriv i).mul ψ)
  have int2 : Integrable (fun x => v 0 x * (χ.val x * (ψ.deriv i).val x)) (volume.restrict U) :=
    integrable_mul_test (v 0) (χ.mul (ψ.deriv i))
  have int3 : Integrable (fun x => v i.succ x * (χ.val x * ψ.val x)) (volume.restrict U) :=
    integrable_mul_test (v i.succ) (χ.mul ψ)
  have e1 : (∫ x in U, mkH1 _ _ hw0 hwi i.succ x * ψ.val x) =
      (∫ x in U, v 0 x * ((χ.deriv i).val x * ψ.val x)) +
        ∫ x in U, v i.succ x * (χ.val x * ψ.val x) := by
    rw [← integral_add int1 int3]
    apply integral_congr_ae
    filter_upwards [mkH1_succ_ae _ _ hw0 hwi i] with x hx
    rw [hx]
    ring
  have hmain : (∫ x in U, v 0 x * (χ.val x * (ψ.deriv i).val x +
      (χ.deriv i).val x * ψ.val x)) = -(∫ x in U, v i.succ x * (χ.val x * ψ.val x)) := by
    calc (∫ x in U, v 0 x * (χ.val x * (ψ.deriv i).val x + (χ.deriv i).val x * ψ.val x))
        = ∫ x in U, v 0 x * ((χ.mul ψ).deriv i).val x := by
          apply integral_congr_ae
          refine ae_of_all _ fun x => ?_
          have hp : ((χ.mul ψ).deriv i).val x =
              χ.val x * (ψ.deriv i).val x + ψ.val x * (χ.deriv i).val x :=
            partialDeriv_mul χ.smooth ψ.smooth i x
          beta_reduce
          rw [hp]
          ring
      _ = -(∫ x in U, v i.succ x * (χ.mul ψ).val x) := hweak (χ.mul ψ) i
      _ = -(∫ x in U, v i.succ x * (χ.val x * ψ.val x)) := rfl
  have hsplit : (∫ x in U, v 0 x * (χ.val x * (ψ.deriv i).val x +
      (χ.deriv i).val x * ψ.val x)) =
      (∫ x in U, v 0 x * (χ.val x * (ψ.deriv i).val x)) +
        ∫ x in U, v 0 x * ((χ.deriv i).val x * ψ.val x) := by
    rw [← integral_add int2 int1]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  rw [e0, e1]
  linarith

/-- **Uniqueness of weak derivatives.** Two `L²` functions on an open set with the same integrals
against every test function agree almost everywhere. -/
theorem ae_eq_of_forall_test_integral_eq (hU : IsOpen U) (hb : Bornology.IsBounded U) {a b : Lp ℝ 2 (volume.restrict U)}
    (h : ∀ ψ : TestFunction U, (∫ x in U, a x * ψ.val x) = ∫ x in U, b x * ψ.val x) :
    (fun x => a x) =ᵐ[volume.restrict U] fun x => b x := by
  have : Fact (volume U < ⊤) := ⟨hb.measure_lt_top⟩
  have hint : IntegrableOn (fun x => a x - b x) U volume :=
    ((Lp.memLp a).integrable one_le_two).sub ((Lp.memLp b).integrable one_le_two)
  have key : ∀ᵐ x ∂volume, x ∈ U → (fun x => a x - b x) x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrableOn ?_
    intro g hg hc hs
    have ha : Integrable (fun x => a x * g x) (volume.restrict U) :=
      integrable_mul_test a ⟨g, hg, hc, hs⟩
    have hb : Integrable (fun x => b x * g x) (volume.restrict U) :=
      integrable_mul_test b ⟨g, hg, hc, hs⟩
    have hψ : (∫ x in U, a x * g x) = ∫ x in U, b x * g x := h ⟨g, hg, hc, hs⟩
    have hfull : (∫ x, g x • (a x - b x)) = ∫ x in U, g x * (a x - b x) := by
      simp only [smul_eq_mul]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hs h'))]
      simp
    have hsub : (∫ x in U, g x * (a x - b x)) = (∫ x in U, a x * g x) - ∫ x in U, b x * g x := by
      rw [← integral_sub ha hb]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    show (∫ x, g x • (a x - b x)) = 0
    rw [hfull, hsub, hψ]
    simp
  refine (ae_restrict_iff' hU.measurableSet).2 ?_
  filter_upwards [key] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

/-- The function coordinate of the graph of a test function. -/
theorem TestFunction.graph_zero_ae (φ : TestFunction U) :
    ∀ᵐ x ∂volume.restrict U, φ.graph 0 x = φ.val x :=
  φ.memLp.coeFn_toLp

/-- The derivative coordinates of the graph of a test function. -/
theorem TestFunction.graph_succ_ae (φ : TestFunction U) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict U, φ.graph i.succ x = (φ.deriv i).val x :=
  (φ.deriv i).memLp.coeFn_toLp

/-- Convergence in `H1Product U` follows from the convergence of the squared `L²(U)` distances of
the coordinates. -/
theorem tendsto_h1_of_integrals {z : ℕ → H1Product U} {w : H1Product U}
    (h0 : Filter.Tendsto (fun n => ∫ x in U, ((z n) 0 x - w 0 x) ^ 2) Filter.atTop (nhds 0))
    (hi : ∀ i : Fin d, Filter.Tendsto (fun n => ∫ x in U, ((z n) i.succ x - w i.succ x) ^ 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto z Filter.atTop (nhds w) := by
  have hcoord : ∀ (n : ℕ) (j : Fin (d + 1)), (∫ x in U, ((z n - w) j x) ^ 2) =
      ∫ x in U, ((z n) j x - w j x) ^ 2 := fun n j => by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z n j) (w j)] with x hx
    change ((z n j - w j) x) ^ 2 = _
    rw [hx]
    rfl
  have hkey : ∀ n, ‖z n - w‖ ^ 2 = (∫ x in U, ((z n) 0 x - w 0 x) ^ 2) +
      ∑ i : Fin d, ∫ x in U, ((z n) i.succ x - w i.succ x) ^ 2 := fun n => by
    rw [h1Product_norm_sq_integral, hcoord n 0]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hcoord n i.succ
  have hsq : Filter.Tendsto (fun n => ‖z n - w‖ ^ 2) Filter.atTop (nhds 0) := by
    have := h0.add (tendsto_finsetSum Finset.univ fun i _ => hi i)
    simpa [hkey] using this
  have hn : Filter.Tendsto (fun n => ‖z n - w‖) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

/-- Convergence in `H1Product U` gives the convergence of the squared `L²(U)` distances of each
coordinate. -/
theorem tendsto_coord_integrals {z : ℕ → H1Product U} {w : H1Product U}
    (h : Filter.Tendsto z Filter.atTop (nhds w)) (j : Fin (d + 1)) :
    Filter.Tendsto (fun n => ∫ x in U, ((z n) j x - w j x) ^ 2) Filter.atTop (nhds 0) := by
  have hn : Filter.Tendsto (fun n => ‖z n - w‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 h
  have hsq : Filter.Tendsto (fun n => ‖z n - w‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using hn.pow 2
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hsq
  have e : (∫ x in U, ((z n) j x - w j x) ^ 2) = ‖z n j - w j‖ ^ 2 := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z n j) (w j)] with x hx
    rw [hx]
    rfl
  rw [e]
  have h1 : ‖z n j - w j‖ ≤ ‖z n - w‖ := PiLp.norm_apply_le (z n - w) j
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end LatticeProb.Elliptic.WeakDirichlet
