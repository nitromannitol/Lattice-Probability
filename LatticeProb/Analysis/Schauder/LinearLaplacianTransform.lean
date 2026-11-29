import LatticeProb.Analysis.HarmonicFunctions.HarmonicIsometry
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.Schauder.CoordinateLaplacian

/-!
# The Laplacian under a linear equivalence

The pullback by an invertible linear map transforms the Laplacian into
the Hessian trace along the images of an orthonormal basis. An isometry
in the input leaves the directions in this trace fixed.
-/

namespace LatticeProb.Analysis.Schauder

open InnerProductSpace Set
open scoped Laplacian

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι]

/-- The Laplacian after a continuous linear change as a Hessian trace. -/
theorem laplacian_comp_continuousLinearEquiv (B : V ≃L[ℝ] V)
    (e : OrthonormalBasis ι ℝ V) (u : V → ℝ) (x : V) :
    Δ (u ∘ B) x = ∑ j, iteratedFDeriv ℝ 2 u (B x) ![B (e j), B (e j)] := by
  have hd := B.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (B x)) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ B) e]
  change (∑ j, iteratedFDeriv ℝ 2 (u ∘ B) x ![e j, e j]) = _
  rw [hd]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Precomposition of the change of variables by an isometry retains the
same Hessian directions and changes only the evaluation point. -/
theorem laplacian_comp_continuousLinearEquiv_comp_linearIsometryEquiv
    (B : V ≃L[ℝ] V) (R : V ≃ₗᵢ[ℝ] V) (e : OrthonormalBasis ι ℝ V)
    (u : V → ℝ) (x : V) :
    Δ ((u ∘ B) ∘ R) x = ∑ j, iteratedFDeriv ℝ 2 u (B (R x)) ![B (e j), B (e j)] := by
  rw [LatticeProb.laplacian_comp_linearIsometryEquiv, laplacian_comp_continuousLinearEquiv B e]

open LatticeProb.Elliptic

variable {d : ℕ}

/-- In coordinate form the transformed principal matrix is the product
of the matrix of the coordinate change and its transpose. -/
theorem coordinateLaplacian_comp_continuousLinearMap (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (x : Fin d → ℝ) :
    laplacian (u ∘ T) x =
      ∑ j, ∑ k, (∑ l, T (Pi.single l 1) j * T (Pi.single l 1) k) *
        secondPartial j k u (T x) := by
  let p (j : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp T
  have h₁ (j l : Fin d) : partialDeriv l (fun y => T y j) x = T (Pi.single l 1) j := by
    change fderiv ℝ (p j) x (Pi.single l 1) = _
    rw [(p j).fderiv]
    rfl
  have h₂ (j l : Fin d) : secondPartial l l (fun y => T y j) x = 0 := by
    have hl : ∀ y : Fin d → ℝ, partialDeriv l (p j) y = T (Pi.single l 1) j := by
      intro y
      rw [partialDeriv, (p j).fderiv]
      rfl
    change secondPartial l l (p j) x = 0
    have hpd : fderiv ℝ (p j) = fun _ => p j := funext fun _ => (p j).fderiv
    have hp' : DifferentiableAt ℝ (fderiv ℝ (p j)) x := by
      rw [hpd]
      exact differentiableAt_const _
    rw [← fderiv_partialDeriv_apply hp', funext hl, fderiv_const_apply]
    rfl
  have hchain (l : Fin d) := secondPartial_comp (S := univ) (T := univ)
    isOpen_univ isOpen_univ T.contDiff.contDiffOn hu.contDiffOn (mapsTo_univ _ _) (mem_univ x) l l
  unfold laplacian
  simp_rw [hchain, h₁, h₂, mul_zero, add_zero, Finset.sum_mul]
  trans ∑ k, ∑ j, ∑ l, secondPartial j k u (T x) * T (Pi.single l 1) j * T (Pi.single l 1) k
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

end LatticeProb.Analysis.Schauder
