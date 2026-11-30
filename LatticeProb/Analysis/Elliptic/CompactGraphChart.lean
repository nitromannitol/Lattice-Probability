import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.GraphShearHolder
import LatticeProb.Analysis.Elliptic.HolderCutoffV2

/-!
# Compactly supported extensions of graph charts

Multiplication by a smooth bump leaves the inverse chart fixed on the
chosen ball and gives a global map with finite coordinate Hölder norms.
-/

namespace LatticeProb.Elliptic

open Set Metric HolderExtension.PatchAssembly
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- On any fixed ball the inverse graph shear agrees with a globally
Lipschitz map whose coordinates have finite second-order Hölder norm. -/
theorem exists_compact_unflattenGraph {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (i : Fin d) (ε : ℝ) {g : E (d := d) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgn : c2HolderNorm σ univ g < ⊤)
    (q : E (d := d)) {R : ℝ} (hR : 0 < R) :
    ∃ (Ψ : E (d := d) → E (d := d)) (K : ℝ≥0), ContDiff ℝ 2 Ψ ∧ LipschitzWith K Ψ ∧
      (∀ j, c2HolderNorm σ univ (fun x => Ψ x j) < ⊤) ∧
      EqOn Ψ (unflattenGraph i ε g) (ball q R) := by
  let χ : ContDiffBump q := ⟨R, 2 * R, hR, by linarith⟩
  let ψ := unflattenGraph i ε g
  let Ψ : E (d := d) → E (d := d) := fun x => χ x • ψ x
  have hψ : ContDiff ℝ 2 ψ :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_unflattenGraph i ε hg.contDiffAt
  have hΨ : ContDiff ℝ 2 Ψ := χ.contDiff.smul hψ
  have hΨc : HasCompactSupport Ψ := χ.hasCompactSupport.smul_right
  have hDΨc : HasCompactSupport (fderiv ℝ Ψ) := hΨc.fderiv ℝ
  obtain ⟨L, hL⟩ := (hΨ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hDΨc
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let K : ℝ≥0 := ⟨L, hL₀⟩
  have hΨLip : LipschitzWith K Ψ := lipschitzWith_of_nnnorm_fderiv_le
    (hΨ.differentiable (by norm_num)) hL
  refine ⟨Ψ, K, hΨ, hΨLip, ?_, ?_⟩
  · let l (j : Fin d) (x : E (d := d)) := χ x * x j
    let G (x : E (d := d)) := χ x * g x
    have hl (j : Fin d) : ContDiff ℝ 3 (l j) := χ.contDiff.mul (contDiff_apply ℝ ℝ j)
    have hln (j : Fin d) : c2HolderNorm σ univ (l j) < ⊤ :=
      c2HolderNorm_lt_top_of_contDiff_three_compactSupport hσ hσ' (hl j) χ.hasCompactSupport.mul_right
    obtain ⟨C, _, hcut⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' χ χ.contDiff χ.hasCompactSupport
    have hGn : c2HolderNorm σ univ G < ⊤ :=
      (hcut g hg hgn).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgn)
    intro j
    by_cases hj : j = i
    · subst j
      have heq : (fun x => Ψ x i) = G + ε • l i := by
        funext x
        simp only [Ψ, ψ, Pi.smul_apply, smul_eq_mul, unflattenGraph, Function.update_self, Pi.add_apply, l, G]
        ring
      rw [heq]
      have hG : ContDiff ℝ 2 G := χ.contDiff.mul hg
      have hl₂ : ContDiff ℝ 2 (l i) := (hl i).of_le (by norm_num)
      apply (c2HolderNorm_add_le σ univ hG (hl₂.const_smul ε)).trans_lt
      change c2HolderNorm σ univ G + c2HolderNorm σ univ (ε • l i) < ⊤
      rw [c2HolderNorm_smul hl₂]
      exact ENNReal.add_lt_top.mpr ⟨hGn, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hln i)⟩
    · simpa only [Ψ, ψ, Pi.smul_apply, smul_eq_mul, unflattenGraph, Function.update_of_ne hj] using hln j
  · intro x hx
    change χ x • ψ x = ψ x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]

end LatticeProb.Elliptic
