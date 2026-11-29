import LatticeProb.Analysis.Elliptic.Holder
import LatticeProb.Analysis.Schauder.SineCoeff
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Coordinate and Euclidean Laplacians

The continuous linear equivalence between Euclidean space and its coordinates
sends each Euclidean basis vector to the corresponding coordinate vector.
-/

namespace LatticeProb.Analysis.Schauder

open LatticeProb.Elliptic Set InnerProductSpace
open scoped Laplacian

variable {d : ℕ}

/-- The Euclidean form of the coordinate Hessian under the coordinate equivalence. -/
theorem secondPartial_comp_euclideanSpace_equiv_symm (u : Euc d → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) :
    secondPartial i j (u ∘ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm) x =
      iteratedFDeriv ℝ 2 u ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm x)
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  let e := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
  have h := e.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (e x)) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ 2 (u ∘ e) x ![Pi.single i 1, Pi.single j 1] = _
  have hvec : (fun k : Fin 2 => e (![Pi.single i 1, Pi.single j 1] k)) =
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    funext k
    fin_cases k <;> rfl
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact congrArg (iteratedFDeriv ℝ 2 u (e x)) hvec

/-- The coordinate trace agrees with the Laplacian used in the heat kernel estimates. -/
theorem laplacian_comp_euclideanSpace_equiv_symm (u : Euc d → ℝ) (x : Fin d → ℝ) :
    Elliptic.laplacian (u ∘ (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm) x =
      laplacianSum u ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm x) := by
  simp only [Elliptic.laplacian, laplacianSum, secondPartial_comp_euclideanSpace_equiv_symm]

/-- The Euclidean Laplacian is the sum in the standard coordinate basis. -/
theorem laplacianSum_eq_laplacian (u : Euc d → ℝ) (x : Euc d) :
    laplacianSum u x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [laplacianSum, EuclideanSpace.basisFun_apply]

end LatticeProb.Analysis.Schauder
