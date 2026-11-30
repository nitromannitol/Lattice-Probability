import LatticeProb.Analysis.Elliptic.HolderInteriorCutoff
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# The coordinate Laplacian of a product

Localizing a solution by multiplication introduces the usual first-order
commutator with the coordinate Laplacian.
-/

namespace LatticeProb.Elliptic

open Filter Set
open scoped BigOperators ContDiff Topology

variable {d : ℕ}

/-- A cutoff supported inside an open smooth locus gives a globally smooth product
of the same differentiability order. -/
theorem contDiff_mul_of_tsupport_subset {n : ℕ∞ω} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {χ u : (Fin d → ℝ) → ℝ} (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ⊆ U)
    (hu : ContDiffOn ℝ n u U) :
    ContDiff ℝ n (χ * u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hx))
  · have h0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχU h))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h0.mono fun y hy => by
      simp only [Pi.mul_apply, hy, Pi.zero_apply, zero_mul])

/-- The product rule for each coordinate Hessian entry. -/
theorem secondPartial_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (i j : Fin d) :
    secondPartial i j (fun y => f y * g y) x =
      f x * secondPartial i j g x + partialDeriv i f x * partialDeriv j g x +
      partialDeriv j f x * partialDeriv i g x + secondPartial i j f x * g x := by
  have hf0 := hf.differentiableAt (by norm_num)
  have hg0 := hg.differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ (partialDeriv j f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hg1 : DifferentiableAt ℝ (partialDeriv j g) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfg' := ((hf.mul hg).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : partialDeriv j (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => f y * partialDeriv j g y + partialDeriv j f y * g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    exact HolderExtension.InteriorCutoff.partialDeriv_mul j
      (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  rw [← fderiv_partialDeriv_apply hfg', he.fderiv_eq]
  have hleft : DifferentiableAt ℝ (fun y => f y * partialDeriv j g y) x := hf0.mul hg1
  have hright : DifferentiableAt ℝ (fun y => partialDeriv j f y * g y) x := hf1.mul hg0
  rw [fderiv_fun_add hleft hright, fderiv_fun_mul hf0 hg1, fderiv_fun_mul hf1 hg0]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_partialDeriv_apply hf',
    fderiv_partialDeriv_apply hg']
  simp only [partialDeriv]
  ring

/-- The commutator of the coordinate Laplacian with multiplication. -/
theorem laplacian_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y * g y) x = f x * laplacian g x +
      2 * (∑ i, partialDeriv i f x * partialDeriv i g x) + laplacian f x * g x := by
  unfold laplacian
  simp_rw [secondPartial_mul hf hg, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end LatticeProb.Elliptic
