import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.CoordinateLaplacianProduct
import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderNormExtension
import LatticeProb.Analysis.Schauder.CompactSchauderEstimate

/-!
# Interior Hölder regularity for the Laplacian

Multiplication by an interior cutoff reduces the local estimate to the
compactly supported whole-space estimate. Only classical differentiability
is needed initially, because the commutator involves first derivatives.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.InteriorCutoff
open scoped ContDiff ENNReal

variable {d : ℕ}

private theorem tsupport_laplacian_subset (f : E d → ℝ) : tsupport (laplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hx'
  have h0 : iteratedFDeriv ℝ 2 f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx' (tsupport_iteratedFDeriv_subset 2 h)
  exact hx (by simp [laplacian, secondPartial, h0])

private theorem contDiff_laplacian_of_smooth {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplacian f) := by
  have h (x : E d) (i : Fin d) : secondPartial i i f x = partialDeriv i (partialDeriv i f) x := by
    have h' := (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    exact (fderiv_partialDeriv_apply h' i i).symm
  have heq : laplacian f = fun x => ∑ i, partialDeriv i (partialDeriv i f) x := by
    funext x
    exact Finset.sum_congr rfl fun i _ => h x i
  rw [heq]
  exact ContDiff.sum fun i _ => contDiff_partialDeriv i (contDiff_partialDeriv i hf)

/-- A classical solution with Hölder Laplacian has finite second-order
Hölder norm on a neighborhood of each interior point. -/
theorem exists_c2HolderNorm_ball_lt_top_of_laplacian {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (E d)} (hU : IsOpen U) {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hf : c0HolderNorm σ U (laplacian u) < ⊤) {p : E d} (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧ c2HolderNorm σ (ball p r) u < ⊤ := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let χ : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let ψ : E d → ℝ := χ
  have hψ : ContDiff ℝ ∞ ψ := χ.contDiff
  have hψc : HasCompactSupport ψ := χ.hasCompactSupport
  have hsupp : tsupport ψ ⊆ U := by
    change tsupport (χ : E d → ℝ) ⊆ U
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hRU
  let v := ψ * u
  have hv : ContDiff ℝ 2 v :=
    contDiff_mul_of_tsupport_subset hU (hψ.of_le (by simp)) hsupp hu
  have hvc : HasCompactSupport v := hψc.mul_right
  obtain ⟨F, _, hF, hFn⟩ := exists_c0HolderNorm_extension hσ hσ'.le hf
  let G (i : Fin d) := partialDeriv i ψ * partialDeriv i u
  let J := laplacian ψ * u
  have hpartial (i : Fin d) : ContDiffOn ℝ 1 (partialDeriv i u) U :=
    (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hG (i : Fin d) : c0HolderNorm σ univ (G i) < ⊤ := by
    have h₁ : ContDiff ℝ 1 (G i) := contDiff_mul_of_tsupport_subset hU
      ((contDiff_partialDeriv i hψ).of_le (by simp)) ((tsupport_partialDeriv_subset i ψ).trans hsupp) (hpartial i)
    have h₂ : HasCompactSupport (G i) := (hasCompactSupport_partialDeriv i hψc).mul_right
    exact c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' h₁ h₂
  have hJ : c0HolderNorm σ univ J < ⊤ := by
    have h₁ : ContDiff ℝ 1 J := contDiff_mul_of_tsupport_subset hU
      ((contDiff_laplacian_of_smooth hψ).of_le (by simp))
      ((tsupport_laplacian_subset ψ).trans hsupp) (hu.of_le (by norm_num))
    have hΔc : HasCompactSupport (laplacian ψ) :=
      IsCompact.of_isClosed_subset hψc (isClosed_tsupport _) (tsupport_laplacian_subset ψ)
    have h₂ : HasCompactSupport J := hΔc.mul_right
    exact c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' h₁ h₂
  have hψF : c0HolderNorm σ univ (ψ * F) < ⊤ :=
    (c0HolderNorm_mul_le ψ F).trans_lt (ENNReal.mul_lt_top
      (c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' (hψ.of_le (by simp)) hψc) (hFn.trans_lt hf))
  have hsum : c0HolderNorm σ univ ((2 : ℝ) • ∑ i, G i) < ⊤ := by
    rw [c0HolderNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((c0HolderNorm_finsetSum_le Finset.univ G).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => hG i))
  have hvΔ : laplacian v = ψ * F + (2 : ℝ) • (∑ i, G i) + J := by
    funext x
    by_cases hx : x ∈ U
    · change laplacian (fun y => ψ y * u y) x = _
      rw [laplacian_mul (hψ.contDiffAt.of_le (by simp)) (hu.contDiffAt (hU.mem_nhds hx))]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, G, J, hF hx]
    · have hψx : x ∉ tsupport ψ := fun h => hx (hsupp h)
      have hψ0 := image_eq_zero_of_notMem_tsupport hψx
      have hp0 (i : Fin d) : partialDeriv i ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hψx (tsupport_partialDeriv_subset i ψ h)
      have hΔ0 : laplacian ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hψx (tsupport_laplacian_subset ψ h)
      have hv0 : laplacian v x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h =>
          hψx (tsupport_mul_subset_left (tsupport_laplacian_subset v h))
      simp [hv0, hψ0, hp0, hΔ0, G, J, Finset.sum_apply]
  have hvn : c0HolderNorm σ univ (laplacian v) < ⊤ := by
    rw [hvΔ]
    exact (c0HolderNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(c0HolderNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hψF, hsum⟩), hJ⟩)
  obtain ⟨M, hM⟩ := hv.continuous.bounded_above_of_compact_support hvc
  obtain ⟨C, _, hmodel⟩ := exists_c2HolderNorm_le_of_compactSupport (d := d) hσ hσ'
  have hvbound : c2HolderNorm σ univ v < ⊤ :=
    (hmodel v hv hvc M _ ((norm_nonneg _).trans (hM p)) ENNReal.toReal_nonneg
      (fun x => by simpa only [Real.norm_eq_abs] using hM x)
      (fun x y => abs_sub_le_holderSeminorm_toReal hvn (mem_univ x) (mem_univ y))).trans_lt ENNReal.ofReal_lt_top
  refine ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRU, ?_⟩
  have hEq : EqOn u v (ball p (R / 4)) := by
    intro x hx
    have hχ : ψ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    change u x = ψ x * u x
    rw [hχ, one_mul]
  rw [c2HolderNorm_congr_on_open isOpen_ball σ hEq]
  exact (PatchAssembly.c2HolderNorm_mono σ (subset_univ _) v).trans_lt hvbound

/-- A classical Dirichlet solution with Hölder data has finite (C^{2,sigma})
norm near every interior point, including in the presence of a mass term. -/
theorem exists_c2HolderNorm_ball_lt_top_of_classicalDirichletSolution {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {U : Set (E d)} (hU : IsOpen U) {a μ : ℝ} (ha : a ≠ 0)
    {f u : E d → ℝ} (hu : IsClassicalDirichletSolution U μ a f u)
    (hf : c0HolderNorm σ (closure U) f < ⊤) {p : E d} (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧ c2HolderNorm σ (ball p r) u < ⊤ := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let χ : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let T := ball p (R / 4)
  have hTU : T ⊆ U := (ball_subset_ball (by linarith)).trans hRU
  have hs : tsupport (χ : E d → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hRU
  let v := (χ : E d → ℝ) * u
  have hv : ContDiff ℝ 1 v :=
    contDiff_mul_of_tsupport_subset hU χ.contDiff hs (hu.1.of_le (by norm_num))
  have hvn := c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' hv χ.hasCompactSupport.mul_right
  have hEq : EqOn u v T := by
    intro x hx
    change u x = χ x * u x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  have hmono {S S' : Set (E d)} (h : S ⊆ S') (g : E d → ℝ) :
      c0HolderNorm σ S g ≤ c0HolderNorm σ S' g :=
    add_le_add (PatchAssembly.supNorm_mono h g) (PatchAssembly.holderSeminorm_mono σ h g)
  have hun : c0HolderNorm σ T u < ⊤ := by
    rw [c0HolderNorm_congr hEq]
    exact (hmono (subset_univ _) v).trans_lt hvn
  have hfn := (hmono (hTU.trans subset_closure) f).trans_lt hf
  have hΔ : EqOn (laplacian u) ((μ / a) • u + (-a⁻¹) • f) T := by
    intro x hx
    change laplacian u x = (μ / a) * u x + (-a⁻¹) * f x
    calc
      _ = (μ * u x - f x) / a := (eq_div_iff ha).2 (by linarith [hu.2.2.2 x (hTU hx)])
      _ = _ := by
        field_simp
        ring
  have hΔn : c0HolderNorm σ T (laplacian u) < ⊤ := by
    rw [c0HolderNorm_congr hΔ]
    apply (c0HolderNorm_add_le _ _).trans_lt
    simp only [c0HolderNorm_smul, ENNReal.add_lt_top]
    exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfn⟩
  obtain ⟨r, hr, hrT, hrn⟩ := exists_c2HolderNorm_ball_lt_top_of_laplacian
    hσ hσ' isOpen_ball (hu.1.mono hTU) hΔn (mem_ball_self (by positivity))
  exact ⟨r, hr, hrT.trans hTU, hrn⟩

end LatticeProb.Analysis.Schauder
