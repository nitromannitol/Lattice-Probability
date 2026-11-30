import LatticeProb.Analysis.Elliptic.DirichletHolderSpace

/-!
# The Laplacian between the Dirichlet Hölder spaces

The Laplacian sums the diagonal Hessian fields. This is a bounded
linear map, and its value agrees with the coordinate Laplacian of the
underlying function.
-/

namespace LatticeProb.Elliptic

open Set

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

variable {d : ℕ}

private abbrev normedLinearMap (V W : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] := V →ₗ[ℝ] W

private abbrev normedContinuousLinearMap (V W : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] := V →L[ℝ] W

/-- Linear operators from compatible Dirichlet jets to scalar Hölder data. -/
abbrev DirichletHolderLinearMap (σ : ℝ) {S : Set (Fin d → ℝ)} (hS : IsOpen S) :=
  normedLinearMap (dirichletHolderSubmodule σ hS) (holderDataSubmodule σ S)

/-- Bounded linear operators from compatible Dirichlet jets to scalar Hölder data. -/
abbrev DirichletHolderContinuousLinearMap (σ : ℝ) {S : Set (Fin d → ℝ)} (hS : IsOpen S) :=
  normedContinuousLinearMap (dirichletHolderSubmodule σ hS) (holderDataSubmodule σ S)

private noncomputable def dirichletDiagonal (σ : ℝ) {S : Set (Fin d → ℝ)}
    (hS : IsOpen S) (i : Fin d) : DirichletHolderContinuousLinearMap σ hS := by
  let P : DirichletHolderLinearMap σ hS :=
    { toFun := fun z => z.1.2.2.2 i i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine P.mkContinuous 1 ?_
  intro z
  rw [one_mul]
  change ‖z.1.2.2.2 i i‖ ≤ ‖z.1‖
  exact (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ i).trans
    ((norm_snd_le z.1.2.2).trans ((norm_snd_le z.1.2).trans (norm_snd_le z.1))))

/-- The bounded coordinate Laplacian on the space with zero boundary values. -/
noncomputable def dirichletLaplacian (σ : ℝ) {S : Set (Fin d → ℝ)} (hS : IsOpen S) :
    DirichletHolderContinuousLinearMap σ hS :=
  ∑ i : Fin d, dirichletDiagonal σ hS i

private noncomputable def holderDataEval {σ : ℝ} {S : Set (Fin d → ℝ)} (x : S) :
    holderDataSubmodule σ S →ₗ[ℝ] ℝ where
  toFun f := f.1.1 x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Evaluating the bounded Laplacian yields the coordinate trace of the Hessian. -/
theorem dirichletLaplacian_apply_val {σ : ℝ} {S : Set (Fin d → ℝ)} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) (x : S) :
    (dirichletLaplacian σ hS z).1.1 x = laplacian (dirichletHolderValue z) x := by
  change holderDataEval x (dirichletLaplacian σ hS z) = _
  rw [dirichletLaplacian, sum_apply, map_sum]
  unfold laplacian
  exact Finset.sum_congr rfl fun i _ => (secondPartial_dirichletHolderValue z i i x).symm

end LatticeProb.Elliptic
