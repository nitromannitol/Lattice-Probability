import LatticeProb.Analysis.PDE.Dirichlet.Maximum
import LatticeProb.Analysis.Elliptic.HolderDefiningGraph

/-!
# Comparison for factorized elliptic operators

A strict maximum principle and a weak comparison principle with a supplied
strict barrier for operators with nonnegative mass.
-/

namespace LatticeProb.Elliptic

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- A factorized second-order operator with drift and nonnegative-sign mass term. -/
def linearEllipticOperator {d : ℕ} {ι : Type*} [Fintype ι]
    (V : (Fin d → ℝ) → ι → (Fin d → ℝ)) (b : (Fin d → ℝ) → (Fin d → ℝ))
    (μ u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ k, iteratedFDeriv ℝ 2 u x ![V x k, V x k]) + fderiv ℝ u x (b x) - μ x * u x

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {U : Set (Fin d → ℝ)} {u w μ : (Fin d → ℝ) → ℝ}
variable {V : (Fin d → ℝ) → ι → (Fin d → ℝ)} {b : (Fin d → ℝ) → (Fin d → ℝ)}

/-- A strictly positive operator prevents a positive maximum in the interior. -/
theorem le_zero_of_linearEllipticOperator_pos
    (hU : IsOpen U) (hcompact : IsCompact (closure U))
    (hμ : ∀ x ∈ U, 0 ≤ μ x) (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hbd : ∀ x ∈ frontier U, u x ≤ 0)
    (hLu : ∀ x ∈ U, 0 < linearEllipticOperator V b μ u x) :
    ∀ x ∈ closure U, u x ≤ 0 := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ huc
  by_cases h : u y ≤ 0
  · exact (hmax hx).trans h
  have hypos : 0 < u y := lt_of_not_ge h
  have hyU : y ∈ U := by
    by_contra hyU
    have hybd : y ∈ frontier U := by
      rw [← closure_sdiff_interior, hU.interior_eq]
      exact ⟨hy, hyU⟩
    exact (not_le_of_gt hypos) (hbd y hybd)
  have hlocal : IsLocalMax u y :=
    hmax.isLocalMax (Filter.mem_of_superset (hU.mem_nhds hyU) subset_closure)
  have hgrad : fderiv ℝ u y = 0 := hlocal.fderiv_eq_zero
  obtain ⟨F, hF, _, heq⟩ := HolderExtension.exists_contDiff_eq_near u y
    (hu.contDiffAt (hU.mem_nhds hyU))
  have hlocalF : IsLocalMax F y := hlocal.congr heq.symm
  have hsecond : iteratedFDeriv ℝ 2 F y = iteratedFDeriv ℝ 2 u y :=
    (heq.iteratedFDeriv ℝ 2).eq_of_nhds
  have hsum : (∑ k, iteratedFDeriv ℝ 2 u y ![V y k, V y k]) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k _
    have hk := OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax hF hlocalF (V y k)
    rw [← hsecond]
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hk
  have hmass : 0 ≤ μ y * u y := mul_nonneg (hμ y hyU) hypos.le
  have hL := hLu y hyU
  simp only [linearEllipticOperator, hgrad, zero_apply, add_zero] at hL
  linarith

private theorem linearEllipticOperator_add_mul (c : ℝ) (x : Fin d → ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    linearEllipticOperator V b μ (fun y => u y + c * w y) x =
      linearEllipticOperator V b μ u x + c * linearEllipticOperator V b μ w x := by
  have hu' := hu.differentiableAt (by norm_num)
  have hw' := hw.differentiableAt (by norm_num)
  have hcw : ContDiffAt ℝ 2 (fun y => c * w y) x := contDiffAt_const.mul hw
  have hsec (v : Fin d → ℝ) :
      iteratedFDeriv ℝ 2 (fun y => c * w y) x ![v, v] =
        c * iteratedFDeriv ℝ 2 w x ![v, v] := by
    change iteratedFDeriv ℝ 2 (fun y => c • w y) x ![v, v] = _
    rw [iteratedFDeriv_const_smul_apply' hw]
    simp only [smul_apply, smul_eq_mul]
  unfold linearEllipticOperator
  rw [fderiv_fun_add hu' (hw'.const_mul c), fderiv_const_mul hw']
  simp only [fun_iteratedFDeriv_add_apply hu hcw, add_apply, hsec, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A non-strict maximum principle with a supplied nonpositive strict barrier. -/
theorem le_zero_of_linearEllipticOperator_nonneg_of_barrier
    (hU : IsOpen U) (hcompact : IsCompact (closure U))
    (hμ : ∀ x ∈ U, 0 ≤ μ x) (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) (hbd : ∀ x ∈ frontier U, u x ≤ 0)
    (hLu : ∀ x ∈ U, 0 ≤ linearEllipticOperator V b μ u x)
    (hw : ContDiffOn ℝ 2 w U) (hwc : ContinuousOn w (closure U))
    (hw0 : ∀ x ∈ closure U, w x ≤ 0)
    (hwL : ∀ x ∈ U, 0 < linearEllipticOperator V b μ w x) :
    ∀ x ∈ closure U, u x ≤ 0 := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : u x + ε * w x ≤ 0 := by
    apply le_zero_of_linearEllipticOperator_pos (V := V) (b := b) (μ := μ)
      hU hcompact hμ (hu.add (contDiffOn_const.mul hw)) (huc.add (continuousOn_const.mul hwc))
      ?_ ?_ x hx
    · intro y hy
      exact add_nonpos (hbd y hy) (mul_nonpos_of_nonneg_of_nonpos hε.le (hw0 y (frontier_subset_closure hy)))
    · intro y hy
      rw [linearEllipticOperator_add_mul ε y (hu.contDiffAt (hU.mem_nhds hy))
        (hw.contDiffAt (hU.mem_nhds hy))]
      exact add_pos_of_nonneg_of_pos (hLu y hy) (mul_pos hε (hwL y hy))
  have ht : Tendsto (fun ε : ℝ => u x + ε * w x) (𝓝[>] 0) (𝓝 (u x)) := by
    have hc : Continuous (fun ε : ℝ => u x + ε * w x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, u x + ε * w x ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heps ε hε
  exact le_of_tendsto ht he

end
end LatticeProb.Elliptic
