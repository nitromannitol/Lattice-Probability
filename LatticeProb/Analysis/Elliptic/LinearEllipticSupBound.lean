import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.Elliptic.LinearEllipticBoundaryStability

/-!
# Uniform Dirichlet sup bounds for factorized operators

A single exponential barrier bounds all solutions whose directional
ellipticity, drift, and mass satisfy the same inequalities.
-/

namespace LatticeProb.Elliptic

open Set
open scoped ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev E := Fin d → ℝ

/-- The factorized operator commutes with scalar multiplication. -/
theorem linearEllipticOperator_smul {V : E (d := d) → ι → E (d := d)}
    {b : E (d := d) → E (d := d)} {μ u : E (d := d) → ℝ} {x : E (d := d)}
    (hu : ContDiffAt ℝ 2 u x) (t : ℝ) :
    linearEllipticOperator V b μ (t • u) x = t * linearEllipticOperator V b μ u x := by
  unfold linearEllipticOperator
  rw [fderiv_const_smul (hu.differentiableAt (by norm_num)) t]
  simp only [iteratedFDeriv_const_smul_apply hu, Pi.smul_apply, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The supremum of a zero-boundary solution is bounded by the forcing
supremum, uniformly for a family with common coefficient bounds. -/
theorem exists_supNorm_le_of_linearEllipticOperator {U : Set (E (d := d))}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (i : Fin d) {R lam B : ℝ}
    (hR : 0 ≤ R) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hcoord : ∀ x ∈ closure U, |x i| ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : E (d := d) → ι → E (d := d)} {b : E (d := d) → E (d := d)}
      {μ f u : E (d := d) → ℝ},
      (∀ x ∈ U, lam ≤ ∑ k, (V x k i) ^ 2) →
      (∀ x ∈ U, |b x i| ≤ B) → (∀ x ∈ U, 0 ≤ μ x) →
      ContDiffOn ℝ 2 u U → ContinuousOn u (closure U) →
      (∀ x ∈ frontier U, u x = 0) →
      (∀ x ∈ U, linearEllipticOperator V b μ u x = f x) →
      supNorm U f < ⊤ → supNorm U u ≤ ENNReal.ofReal C * supNorm U f := by
  obtain ⟨C, hC, w, hw, hwbd, hwop⟩ := exists_exponential_barrier_uniform
    (ι := ι) i hR hlam hB hcoord
  refine ⟨C, hC, ?_⟩
  intro V b μ f u hA hb hμ hu huc hu0 hEq hf
  let M := (supNorm U f).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hfM (x : E (d := d)) (hx : x ∈ U) : |f x| ≤ M := abs_le_supNorm_toReal hf hx
  have hW (x : E (d := d)) (hx : x ∈ U) : 1 ≤ linearEllipticOperator V b μ w x :=
    hwop hA hb hμ x hx
  have hside {p : E (d := d) → ℝ} (hp : ContDiffOn ℝ 2 p U)
      (hpc : ContinuousOn p (closure U)) (hp0 : ∀ x ∈ frontier U, p x = 0)
      (hpL : ∀ x ∈ U, -M ≤ linearEllipticOperator V b μ p x) :
      ∀ x ∈ closure U, p x ≤ C * M := by
    let v := p - (-M) • w
    have hwM : ContDiff ℝ 2 ((-M) • w) := by
      change ContDiff ℝ 2 (fun x => (-M) • w x)
      exact hw.const_smul (-M)
    have hv : ContDiffOn ℝ 2 v U := hp.sub hwM.contDiffOn
    have hvc : ContinuousOn v (closure U) := hpc.sub hwM.continuous.continuousOn
    have hv0 (x : E (d := d)) (hx : x ∈ frontier U) : v x ≤ 0 := by
      change p x - (-M) * w x ≤ 0
      rw [hp0 x hx, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hM)
        (hwbd x (frontier_subset_closure hx)).2)
    have hvL (x : E (d := d)) (hx : x ∈ U) : 0 ≤ linearEllipticOperator V b μ v x := by
      unfold v
      rw [linearEllipticOperator_sub (hp.contDiffAt (hU.mem_nhds hx)) hwM.contDiffAt,
        linearEllipticOperator_smul hw.contDiffAt]
      have h := mul_le_mul_of_nonneg_left (hW x hx) hM
      rw [mul_one] at h
      linarith [hpL x hx]
    intro x hx
    have h := le_zero_of_linearEllipticOperator_nonneg_of_barrier hU hUc hμ hv hvc hv0 hvL
      hw.contDiffOn hw.continuous.continuousOn (fun y hy => (hwbd y hy).2)
      (fun y hy => zero_lt_one.trans_le (hW y hy)) x hx
    change p x - (-M) * w x ≤ 0 at h
    have hbound := mul_le_mul_of_nonpos_left (hwbd x hx).1 (neg_nonpos.mpr hM)
    calc
      p x ≤ (-M) * w x := sub_nonpos.mp h
      _ ≤ (-M) * (-C) := hbound
      _ = _ := by ring
  have hu' (x : E (d := d)) (hx : x ∈ closure U) : |u x| ≤ C * M := by
    have hup := hside hu huc hu0 (fun y hy => (hEq y hy).symm ▸ (abs_le.mp (hfM y hy)).1) x hx
    have hneg := hside (p := (-1 : ℝ) • u) (hu.const_smul (-1 : ℝ)) (huc.const_smul (-1 : ℝ))
      (fun y hy => by simp [hu0 y hy])
      (fun y hy => by
        rw [linearEllipticOperator_smul (hu.contDiffAt (hU.mem_nhds hy)), hEq y hy]
        linarith [(abs_le.mp (hfM y hy)).2]) x hx
    change (-1 : ℝ) * u x ≤ C * M at hneg
    exact abs_le.mpr ⟨by linarith, hup⟩
  have h := supNorm_le_of_abs_bound (fun y hy => hu' y (subset_closure hy))
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hf.ne] at h
  exact h

end LatticeProb.Elliptic
