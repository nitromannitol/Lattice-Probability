import LatticeProb.Analysis.Elliptic.ExponentialBarrier

/-!
# Stability with respect to Dirichlet boundary data

For solutions to the same equation, the maximum principle controls their
uniform difference by the uniform difference of their boundary values.
-/

namespace LatticeProb.Elliptic

open Set

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {V : (Fin d → ℝ) → ι → (Fin d → ℝ)} {b : (Fin d → ℝ) → (Fin d → ℝ)}
variable {μ : (Fin d → ℝ) → ℝ}

/-- The factorized operator is linear under subtraction of twice differentiable functions. -/
theorem linearEllipticOperator_sub {u v : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    linearEllipticOperator V b μ (u - v) x =
      linearEllipticOperator V b μ u x - linearEllipticOperator V b μ v x := by
  unfold linearEllipticOperator
  rw [fderiv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  simp only [iteratedFDeriv_sub_apply hu hv, sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

/-- The mass term is the only contribution of the operator on a constant. -/
theorem linearEllipticOperator_const (M : ℝ) (x : Fin d → ℝ) :
    linearEllipticOperator V b μ (fun _ => M) x = -(μ x * M) := by
  simp [linearEllipticOperator, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]

/-- Changing the boundary values of a solution of the same equation changes
its value by at most the supremum of the change on the boundary. -/
theorem abs_sub_le_of_linearEllipticOperator_eq {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hcompact : IsCompact (closure U)) (i : Fin d)
    {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hA : ∀ x ∈ U, lam ≤ ∑ k, (V x k i) ^ 2)
    (hb : ∀ x ∈ U, |b x i| ≤ B) (hμ : ∀ x ∈ U, 0 ≤ μ x)
    {u v : (Fin d → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hop : ∀ x ∈ U, linearEllipticOperator V b μ u x = linearEllipticOperator V b μ v x)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ frontier U, |u x - v x| ≤ M) :
    ∀ x ∈ closure U, |u x - v x| ≤ M := by
  have hside {p q : (Fin d → ℝ) → ℝ} (hp : ContDiffOn ℝ 2 p U) (hq : ContDiffOn ℝ 2 q U)
      (hpc : ContinuousOn p (closure U)) (hqc : ContinuousOn q (closure U))
      (hLp : ∀ x ∈ U, linearEllipticOperator V b μ p x = linearEllipticOperator V b μ q x)
      (hpb : ∀ x ∈ frontier U, p x - q x ≤ M) : ∀ x ∈ closure U, p x - q x ≤ M := by
    let w := (p - q) - fun _ => M
    have hw : ContDiffOn ℝ 2 w U := (hp.sub hq).sub contDiffOn_const
    have hwc : ContinuousOn w (closure U) := (hpc.sub hqc).sub continuousOn_const
    have hw0 (x : Fin d → ℝ) (hx : x ∈ frontier U) : w x ≤ 0 := sub_nonpos.mpr (hpb x hx)
    have hwL (x : Fin d → ℝ) (hx : x ∈ U) : 0 ≤ linearEllipticOperator V b μ w x := by
      have hp' := hp.contDiffAt (hU.mem_nhds hx)
      have hq' := hq.contDiffAt (hU.mem_nhds hx)
      have hpq : ContDiffAt ℝ 2 (p - q) x := hp'.sub hq'
      have hconst : ContDiffAt ℝ 2 (fun _ : Fin d → ℝ => M) x := contDiffAt_const
      unfold w
      rw [linearEllipticOperator_sub hpq hconst,
        linearEllipticOperator_sub hp' hq', linearEllipticOperator_const, hLp x hx,
        sub_self, zero_sub, neg_neg]
      exact mul_nonneg (hμ x hx) hM
    exact fun x hx => sub_nonpos.mp
      (le_zero_of_linearEllipticOperator_nonneg hU hcompact i hlam hB hA hb hμ hw hwc hw0 hwL x hx)
  intro x hx
  have huv := hside hu hv huc hvc hop (fun y hy => (abs_le.mp (hbd y hy)).2) x hx
  have hvu := hside hv hu hvc huc (fun y hy => (hop y hy).symm)
    (fun y hy => by linarith [(abs_le.mp (hbd y hy)).1]) x hx
  exact abs_le.mpr ⟨by linarith, huv⟩

end LatticeProb.Elliptic
