import LatticeProb.Analysis.Elliptic.BoundaryFlattening
import LatticeProb.Analysis.Elliptic.HolderNormAlgebra
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly

/-!
# Hölder norms of graph chart coordinates

On bounded sets the linear coordinates have finite second-order Hölder
norm. This gives the coordinate bounds for the graph shear and its inverse.
-/

namespace LatticeProb.Elliptic

open Set Metric HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ} {σ : ℝ} {S : Set (Fin d → ℝ)}

/-- A scalar multiple scales the second-order Hölder norm by its absolute value. -/
theorem c2HolderNorm_smul {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (a : ℝ) :
    c2HolderNorm σ S (a • u) = ENNReal.ofReal |a| * c2HolderNorm σ S u := by
  have hp (i : Fin d) : partialDeriv i (a • u) = a • partialDeriv i u := by
    funext x
    unfold partialDeriv
    rw [fderiv_const_smul (hu.differentiable (by norm_num) x) a]
    rfl
  have hh (i j : Fin d) : secondPartial i j (a • u) = a • secondPartial i j u := by
    funext x
    unfold secondPartial
    rw [iteratedFDeriv_const_smul_apply hu.contDiffAt]
    rfl
  simp only [c2HolderNorm, hp, hh, supNorm_smul, holderSeminorm_smul]
  simp_rw [← Finset.mul_sum]
  rw [mul_add, mul_add, mul_add]

private theorem c2HolderNorm_coordinate_lt_top (hS : Bornology.IsBounded S) (k : Fin d) :
    c2HolderNorm σ S (fun x => x k) < ⊤ := by
  obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : Fin d → ℝ)
  have hcont : ContDiff ℝ 2 (fun x : Fin d → ℝ => x k) := contDiff_apply ℝ ℝ k
  have hp (i : Fin d) : partialDeriv i (fun x => x k) = fun _ => (Pi.single i 1 : Fin d → ℝ) k := by
    funext x
    unfold partialDeriv
    rw [(hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv]
    rfl
  have hh (i j : Fin d) (x : Fin d → ℝ) : secondPartial i j (fun x => x k) x = 0 := by
    rw [secondPartial_eq_fderiv_partialDeriv hcont, hp j, fderiv_const_apply]
    rfl
  refine (c2HolderNorm_le_of_bounds (B₀ := M) (B₁ := 1) (B₂ := 0) (H := 0) ?_ ?_ ?_ ?_).trans_lt ?_
  · intro x hx
    have h := norm_le_pi_norm x k
    rw [Real.norm_eq_abs] at h
    exact h.trans (mem_closedBall_zero_iff.mp (hM hx))
  · intro i x _
    rw [hp i, Pi.single_apply]
    split_ifs <;> simp
  · intro i j x _
    rw [hh, abs_zero]
  · intro i j x _ y _
    simp only [hh, sub_self, abs_zero, zero_mul, le_refl]
  · exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩,
          ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩,
        ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩

private theorem c2HolderNorm_graph_coordinate_lt_top {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgn : c2HolderNorm σ Set.univ g < ⊤)
    (hS : Bornology.IsBounded S) (a b : ℝ) (i : Fin d) :
    c2HolderNorm σ S (a • g + b • (fun x => x i)) < ⊤ := by
  have hgS := (c2HolderNorm_mono σ (subset_univ S) g).trans_lt hgn
  let l : (Fin d → ℝ) → ℝ := fun x => x i
  have hl : ContDiff ℝ 2 l := contDiff_apply ℝ ℝ i
  have hga : ContDiff ℝ 2 (a • g) := hg.const_smul a
  have hlb : ContDiff ℝ 2 (b • l) := hl.const_smul b
  have hsum := c2HolderNorm_add_le σ S hga hlb
  change c2HolderNorm σ S (a • g + b • l) < ⊤
  refine hsum.trans_lt ?_
  rw [c2HolderNorm_smul (σ := σ) (S := S) hg a, c2HolderNorm_smul (σ := σ) (S := S) hl b]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgS,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (c2HolderNorm_coordinate_lt_top hS i)⟩

/-- The coordinate functions of the graph shear have finite Hölder norm on bounded sets. -/
theorem c2HolderNorm_flattenGraph_coord_lt_top (i : Fin d) (ε : ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgn : c2HolderNorm σ Set.univ g < ⊤)
    (hS : Bornology.IsBounded S) (j : Fin d) :
    c2HolderNorm σ S (fun x => flattenGraph i ε g x j) < ⊤ := by
  by_cases hj : j = i
  · subst j
    have heq : (fun x => flattenGraph i ε g x i) = (-ε) • g + ε • (fun x => x i) := by
      funext x
      simp only [flattenGraph, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact c2HolderNorm_graph_coordinate_lt_top hg hgn hS (-ε) ε i
  · simpa only [flattenGraph, Function.update_of_ne hj] using c2HolderNorm_coordinate_lt_top (σ := σ) hS j

/-- The coordinate functions of the inverse graph shear have finite Hölder norm on bounded sets. -/
theorem c2HolderNorm_unflattenGraph_coord_lt_top (i : Fin d) (ε : ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hgn : c2HolderNorm σ Set.univ g < ⊤)
    (hS : Bornology.IsBounded S) (j : Fin d) :
    c2HolderNorm σ S (fun x => unflattenGraph i ε g x j) < ⊤ := by
  by_cases hj : j = i
  · subst j
    have heq : (fun x => unflattenGraph i ε g x i) =
        (1 : ℝ) • g + ε • (fun x => x i) := by
      funext x
      simp only [unflattenGraph, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        one_mul]
    rw [heq]
    exact c2HolderNorm_graph_coordinate_lt_top hg hgn hS 1 ε i
  · simpa only [unflattenGraph, Function.update_of_ne hj] using c2HolderNorm_coordinate_lt_top (σ := σ) hS j

end LatticeProb.Elliptic
