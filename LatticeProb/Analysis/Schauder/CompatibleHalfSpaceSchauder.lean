import LatticeProb.Analysis.Elliptic.HolderPatchAssembly
import LatticeProb.Analysis.Elliptic.OddReflection
import LatticeProb.Analysis.Schauder.CompactSchauderEstimate

/-!
# A flat-boundary Schauder estimate with vanishing forcing trace

The odd extension is twice continuously differentiable when the solution
and its Laplacian vanish on the face. Its whole-space estimate controls
the derivatives on the original half-space.
-/

namespace LatticeProb.Analysis.Schauder

open LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Euclidean.Lattice (radius radius_nonneg)
open Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem supNorm_congr {S : Set (E d)} {f g : E d → ℝ} (h : EqOn f g S) :
    supNorm S f = supNorm S g := by
  unfold supNorm
  exact iSup_congr fun x => iSup_congr fun hx => by rw [h hx]

private theorem holderSeminorm_congr {S : Set (E d)} {f g : E d → ℝ}
    (σ : ℝ) (h : EqOn f g S) : holderSeminorm σ S f = holderSeminorm σ S g := by
  unfold holderSeminorm
  exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y =>
    iSup_congr fun hy => iSup_congr fun _ => by rw [h hx, h hy]

private theorem c2HolderNorm_congr_on_open {S : Set (E d)} (hS : IsOpen S)
    {f g : E d → ℝ} (σ : ℝ) (h : EqOn f g S) :
    c2HolderNorm σ S f = c2HolderNorm σ S g := by
  have hn (x : E d) (hx : x ∈ S) : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hS.mem_nhds hx) h
  have h1 (i : Fin d) : EqOn (partialDeriv i f) (partialDeriv i g) S := by
    intro x hx
    unfold partialDeriv
    rw [(hn x hx).fderiv_eq]
  have h2 (i j : Fin d) : EqOn (secondPartial i j f) (secondPartial i j g) S := by
    intro x hx
    unfold secondPartial
    rw [((hn x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
  simp only [c2HolderNorm, supNorm_congr h, supNorm_congr (h1 _),
    supNorm_congr (h2 _ _), holderSeminorm_congr σ (h2 _ _)]

private def reflectionHomeomorph (i : Fin d) : E d ≃ₜ E d where
  toFun := reflect i 1
  invFun := reflect i 1
  left_inv x := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [reflect]
    · simp [reflect, Function.update_of_ne hji]
  right_inv x := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [reflect]
    · simp [reflect, Function.update_of_ne hji]
  continuous_toFun := by
    exact (continuous_update i).comp (continuous_id.prodMk ((continuous_apply i).neg.div_const 1))
  continuous_invFun := by
    exact (continuous_update i).comp (continuous_id.prodMk ((continuous_apply i).neg.div_const 1))

private theorem hasCompactSupport_oddReflect (i : Fin d) {u : E d → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (oddReflect i u) := by
  have href := hu.comp_homeomorph (reflectionHomeomorph i)
  apply HasCompactSupport.of_support_subset_isCompact (hu.isCompact.union href.isCompact)
  intro x hx
  by_cases hx0 : 0 ≤ x i
  · left
    apply subset_tsupport
    simpa [Function.mem_support, oddReflect, hx0] using hx
  · right
    apply subset_tsupport
    change u (reflect i 1 x) ≠ 0
    simpa [Function.mem_support, oddReflect, hx0] using hx

/-- Compactly supported solutions with vanishing value and Laplacian on the flat face obey the
Schauder estimate on the half-space. -/
theorem exists_c2HolderNorm_halfSpace_le_of_zero_trace {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (u : E d → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x i = 0 → u x = 0) → (∀ x, x i = 0 → laplacian u x = 0) →
      ∀ M H : ℝ, 0 ≤ M → 0 ≤ H →
      (∀ x, 0 ≤ x i → |u x| ≤ M) →
      (∀ x, 0 ≤ x i → |laplacian u x| ≤ H) →
      (∀ x y, 0 ≤ x i → 0 ≤ y i → |laplacian u x - laplacian u y| ≤ H * radius (x - y) ^ σ) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal (C * (M + H)) := by
  obtain ⟨C, hC, hCest⟩ := exists_c2HolderNorm_le_of_compactSupport (d := d) hσ hσ'
  refine ⟨4 * C, by positivity, ?_⟩
  intro i u hu huc hu0 huΔ M H hM hH huM hΔM hinc
  let S : Set (E d) := {x | 0 ≤ x i}
  let v := oddReflect i u
  have hnormal (x : E d) (hx : x i = 0) : secondPartial i i u x = 0 :=
    (secondPartial_normal_eq_laplacian_of_zero_trace i hu hu0 hx).trans (huΔ x hx)
  have hv : ContDiff ℝ 2 v := contDiff_oddReflect_of_zero_trace i hu hu0 hnormal
  have hvc : HasCompactSupport v := hasCompactSupport_oddReflect i huc
  have hreflect (x : E d) (hx : ¬ 0 ≤ x i) : reflect i 1 x ∈ S := by
    change 0 ≤ reflect i 1 x i
    simpa only [reflect, Function.update_self, div_one] using neg_nonneg.mpr (le_of_not_ge hx)
  have huniv : S ∪ reflect i 1 '' S = univ := by
    ext x
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    by_cases hx : 0 ≤ x i
    · exact Or.inl hx
    · exact Or.inr ⟨reflect i 1 x, hreflect x hx, (reflectionHomeomorph i).left_inv x⟩
  have hvM (x : E d) : |v x| ≤ M := by
    by_cases hx : 0 ≤ x i
    · simpa only [v, oddReflect, ite_eq_left hx] using huM x hx
    · simpa only [v, oddReflect, ite_eq_right hx, abs_neg] using huM _ (hreflect x hx)
  have hS (x : E d) (hx : x ∈ S) : 0 ≤ x i ∧ Function.update x i 0 ∈ S :=
    ⟨hx, by simp [S]⟩
  have hg : c0HolderNorm σ S (laplacian u) ≤ ENNReal.ofReal (2 * H) := by
    rw [c0HolderNorm, two_mul, ENNReal.ofReal_add hH hH]
    exact add_le_add (supNorm_le_of_abs_bound fun x hx => hΔM x hx)
      (holderSeminorm_le_of_increment_bound fun x hx y hy => hinc x y hx hy)
  have hvlap : c0HolderNorm σ univ (laplacian v) ≤ ENNReal.ofReal (4 * H) := by
    rw [show laplacian v = oddReflect i (laplacian u) from laplacian_oddReflect i hu hu0 huΔ,
      ← huniv]
    refine (c0HolderNorm_oddReflect_le i hσ hσ' hS (fun x _ hx => huΔ x hx)).trans ?_
    calc
      _ ≤ 2 * ENNReal.ofReal (2 * H) := mul_le_mul' le_rfl hg
      _ = ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (2 * H) := by norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hfin : c0HolderNorm σ univ (laplacian v) < ⊤ := hvlap.trans_lt ENNReal.ofReal_lt_top
  have hhfin : holderSeminorm σ univ (laplacian v) < ⊤ := le_add_self.trans_lt hfin
  have hseminorm : (holderSeminorm σ univ (laplacian v)).toReal ≤ 4 * H := by
    have hstep : holderSeminorm σ univ (laplacian v) ≤ ENNReal.ofReal (4 * H) :=
      le_add_self.trans hvlap
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hvc0 (x y : E d) : |laplacian v x - laplacian v y| ≤ 4 * H * radius (x - y) ^ σ :=
    (abs_sub_le_holderSeminorm_toReal hfin (mem_univ x) (mem_univ y)).trans
      (mul_le_mul_of_nonneg_right hseminorm (Real.rpow_nonneg (radius_nonneg _) _))
  have hvbound := hCest v hv hvc M (4 * H) hM (by positivity) hvM hvc0
  have hopen : IsOpen (halfSpace i) := isOpen_lt continuous_const (continuous_apply i)
  have heq : EqOn u v (halfSpace i) := fun x hx => by
    simp [v, oddReflect, (show 0 ≤ x i from (show 0 < x i from hx).le)]
  rw [c2HolderNorm_congr_on_open hopen σ heq]
  refine (HolderExtension.PatchAssembly.c2HolderNorm_mono σ (subset_univ _) v).trans (hvbound.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end
end LatticeProb.Analysis.Schauder
