import LatticeProb.Analysis.Elliptic.BoundaryFlattening
import LatticeProb.Analysis.Elliptic.CompactGraphChart
import LatticeProb.Analysis.Elliptic.HolderCoordinateMaps
import LatticeProb.Analysis.Schauder.AlignedBoundaryFactor

/-!
# Flat charts with normalized frozen coefficients

Translate the flattened boundary point to zero and align the
derivative by a half-space preserving linear change of variables.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal ContDiff

variable {d : ℕ}

/-- A scalar coordinate derivative is the corresponding entry of the
derivative of a vector-valued function. -/
theorem partialDeriv_coord_eq_fderiv_apply {φ : E d → E d} {x : E d}
    (hφ : DifferentiableAt ℝ φ x) (i j : Fin d) :
    partialDeriv i (fun y => φ y j) x = fderiv ℝ φ x (Pi.single i 1) j := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j (φ x)).comp x hφ.hasFDerivAt
  change fderiv ℝ ((fun z => z j) ∘ φ) x (Pi.single i 1) = _
  rw [h.fderiv]
  rfl

/-- The inverse graph shear has finite coordinate norms on bounded balls. -/
theorem c2HolderNorm_ball_unflattenGraph_coord_lt_top {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (i : Fin d) (ε : ℝ) {g : E d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgn : c2HolderNorm σ univ g < ⊤) (p : E d) (r : ℝ) (j : Fin d) :
    c2HolderNorm σ (ball p r) (fun x => unflattenGraph i ε g x j) < ⊤ := by
  let R := max 1 r
  obtain ⟨Ψ, _, _, _, hΨ, he⟩ := exists_compact_unflattenGraph hσ hσ' i ε hg hgn p
    (zero_lt_one.trans_le (le_max_left (1 : ℝ) r))
  have hsub : ball p r ⊆ ball p R := ball_subset_ball (le_max_right _ _)
  have h : EqOn (fun x => unflattenGraph i ε g x j) (fun x => Ψ x j) (ball p r) :=
    fun x hx => congrArg (fun y : E d => y j) (he (hsub hx)).symm
  rw [c2HolderNorm_congr_on_open isOpen_ball σ h]
  exact (c2HolderNorm_mono σ (subset_univ _) _).trans_lt (hΨ j)

set_option maxHeartbeats 400000 in
/-- A boundary chart and its inverse have finite coordinate Hölder norms
on bounded balls. At the central point its principal matrix is the identity. -/
theorem exists_aligned_flat_chart {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {p : E d} (hp : p ∈ frontier U) :
    ∃ (i : Fin d) (r : ℝ) (φ ψ : E d → E d),
      0 < r ∧ ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 ψ ∧ φ p = 0 ∧ ψ 0 = p ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
      (∀ q R j, c2HolderNorm σ (ball q R) (fun x => φ x j) < ⊤) ∧
      (∀ q R j, c2HolderNorm σ (ball q R) (fun x => ψ x j) < ⊤) ∧
      (∀ x ∈ ball p r, (x ∈ U ↔ 0 < φ x i) ∧
        (x ∈ closure U ↔ 0 ≤ φ x i) ∧ (x ∈ frontier U ↔ φ x i = 0)) ∧
      (∀ l j, |partialDeriv l (fun x => φ x j) p| ≤ 1) ∧
      (∀ j k, (∑ l, partialDeriv l (fun x => φ x j) p * partialDeriv l (fun x => φ x k) p) =
        if j = k then (1 : ℝ) else 0) := by
  obtain ⟨i, ε, g, r, hε, hr, hg, hgn, hgind, hp₀, hside⟩ := exists_boundary_flattening hσ hσ' hU hp
  let F := flattenGraph i ε g
  let G := unflattenGraph i ε g
  let q := F p
  have hF : ContDiff ℝ 2 F := contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_flattenGraph i ε hg.contDiffAt
  have hG : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_unflattenGraph i ε hg.contDiffAt
  have hGF : Function.LeftInverse G F := unflattenGraph_flattenGraph i ε g hε hgind
  have hFG : Function.RightInverse G F := flattenGraph_unflattenGraph i ε g hε hgind
  obtain ⟨B, hB, _, _⟩ := exists_frozenGraphDerivative i ε hε
    (hg.differentiable (by norm_num) p) (hgind p) ENNReal.toReal_nonneg
    (fun j => abs_partialDeriv_le_c2HolderNorm_toReal hgn j (mem_univ p))
  obtain ⟨T, a, ha, hT, hT₀, hT₁⟩ := exists_aligned_boundaryFactor i B
  let A (x : E d) := T.symm (x - q)
  let A' (x : E d) := q + T x
  let φ := A ∘ F
  let ψ := G ∘ A'
  have hA (n : ℕ∞) : ContDiff ℝ n A := T.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hA' (n : ℕ∞) : ContDiff ℝ n A' := contDiff_const.add T.contDiff
  have hφ : ContDiff ℝ 2 φ := (hA 2).comp hF
  have hψ : ContDiff ℝ 2 ψ := hG.comp (hA' 2)
  have hφp : φ p = 0 := by change T.symm (F p - F p) = 0; rw [sub_self, map_zero]
  have hψ0 : ψ 0 = p := by
    change G (F p + T 0) = p
    rw [map_zero, add_zero, hGF p]
  have hInv : Function.LeftInverse ψ φ := by
    intro x
    change G (q + T (T.symm (F x - q))) = x
    rw [T.apply_symm_apply, show q + (F x - q) = F x by abel, hGF x]
  have hInv' : Function.RightInverse ψ φ := by
    intro y
    change T.symm (F (G (q + T y)) - q) = y
    rw [hFG, add_sub_cancel_left, T.symm_apply_apply]
  have hFn (x : E d) (R : ℝ) (j : Fin d) :
      c2HolderNorm σ (ball x R) (fun y => F y j) < ⊤ := by
    have he : F = unflattenGraph i ε ((-ε) • g) := by
      funext y j
      by_cases hj : j = i
      · subst j
        simp only [F, flattenGraph, unflattenGraph, Function.update_self, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [F, flattenGraph, unflattenGraph, Function.update_of_ne hj]
    rw [he]
    have hgs : ContDiff ℝ 2 ((-ε) • g) := by
      change ContDiff ℝ 2 (fun y => (-ε) • g y)
      exact hg.const_smul (-ε)
    apply c2HolderNorm_ball_unflattenGraph_coord_lt_top hσ hσ' i ε hgs
    rw [c2HolderNorm_smul hg]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgn
  have hAcoord (x : E d) (R : ℝ) (j : Fin d) :
      c2HolderNorm σ (ball x R) (fun y => A y j) < ⊤ :=
    c2HolderNorm_ball_lt_top_of_contDiff_three hσ hσ' ((contDiff_apply ℝ ℝ j).comp (hA 3)) x R
  have hA'coord (x : E d) (R : ℝ) (j : Fin d) :
      c2HolderNorm σ (ball x R) (fun y => A' y j) < ⊤ :=
    c2HolderNorm_ball_lt_top_of_contDiff_three hσ hσ' ((contDiff_apply ℝ ℝ j).comp (hA' 3)) x R
  have hD : fderiv ℝ F p = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin d)).ext
    intro l
    ext j
    change fderiv ℝ F p ((Pi.basisFun ℝ (Fin d)) l) j = B ((Pi.basisFun ℝ (Fin d)) l) j
    rw [Pi.basisFun_apply, ← partialDeriv_coord_eq_fderiv_apply (hF.differentiable (by norm_num) p),
      partialDeriv_flattenGraph i ε (hg.differentiable (by norm_num) p), hB]
  have hDφ : fderiv ℝ φ p = T.symm.toContinuousLinearMap.comp B.toContinuousLinearMap := by
    have hF' := hF.differentiable (by norm_num) p
    have hsub := hF'.hasFDerivAt.sub_const q
    change fderiv ℝ (T.symm.toContinuousLinearMap ∘ (fun x => F x - q)) p = _
    rw [(T.symm.toContinuousLinearMap.hasFDerivAt.comp p hsub).fderiv, hD]
  have hCoord (l j : Fin d) : partialDeriv l (fun x => φ x j) p = T.symm (B (Pi.single l 1)) j := by
    rw [partialDeriv_coord_eq_fderiv_apply (hφ.differentiable (by norm_num) p), hDφ]
    rfl
  refine ⟨i, r, φ, ψ, hr, hφ, hψ, hφp, hψ0, hInv, hInv', ?_, ?_, ?_, ?_, ?_⟩
  · intro x R j
    exact c2HolderNorm_ball_comp_coord_lt_top hσ hσ' (φ := F) (ψ := A) hF (hA 2) hFn hAcoord x R j
  · intro x R j
    exact c2HolderNorm_ball_comp_coord_lt_top hσ hσ' (φ := A') (ψ := G) (hA' 2) hG hA'coord
      (c2HolderNorm_ball_unflattenGraph_coord_lt_top hσ hσ' i ε hg hgn) x R j
  · intro x hx
    have h := hT (φ x)
    change T (T.symm (F x - q)) i = a * φ x i at h
    rw [T.apply_symm_apply, Pi.sub_apply, show q i = 0 from hp₀, sub_zero] at h
    have hsides := hside x hx
    change (x ∈ U ↔ 0 < F x i) ∧ (x ∈ closure U ↔ 0 ≤ F x i) ∧
      (x ∈ frontier U ↔ F x i = 0) at hsides
    rw [h] at hsides
    simpa only [mul_pos_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha,
      mul_eq_zero, or_iff_right ha.ne'] using hsides
  · simpa only [hCoord] using hT₀
  · simpa only [hCoord] using hT₁

end LatticeProb.Analysis.Schauder
