import LatticeProb.Analysis.Elliptic.HolderConvexProductBound
import LatticeProb.Analysis.Schauder.NestedBoundarySchauder
import LatticeProb.Analysis.Schauder.UnitBallBoundaryLimit
import LatticeProb.Analysis.Schauder.UnitBallSmoothBoundaryDirichlet

/-!
# Boundary regularity for a small principal perturbation on a ball

The principal perturbation is small in the scalar Hölder norm. Smooth
Dirichlet approximants, the local homogeneous Schauder estimate, and
boundary comparison then give the boundary regularity of a classical
solution with zero values on a cap.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal ContDiff

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

set_option maxHeartbeats 400000 in
/-- Small principal perturbations preserve local boundary regularity
on a cap where the classical solution has zero boundary values. -/
theorem exists_unitBall_boundary_regularity_of_small_principal
    (hGT : LatticeProb.External.GilbargTrudingerSchauderEstimate)
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1))
    {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ (p : E d) {r : ℝ}, 0 < r → r ≤ 1 → ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ c0HolderNorm σ univ χ ≤ ENNReal.ofReal (M * r⁻¹ ^ 3) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : E d → ι → E d} {b : E d → E d} {c f v : E d → ℝ},
        (∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) ≤ ENNReal.ofReal δ) →
        (∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤) →
        c0HolderNorm σ (Ball d) c < ⊤ → (∀ x ∈ Ball d, 0 ≤ c x) →
        c0HolderNorm σ (Ball d) f < ⊤ → ContDiffOn ℝ 2 v (Ball d) →
        ContinuousOn v (closure (Ball d)) → EqOn (linearEllipticOperator V b c v) f (Ball d) →
        ∀ p ∈ frontier (Ball d), ∀ R > (0 : ℝ),
          (∀ x ∈ frontier (Ball d) ∩ ball p R, v x = 0) →
          ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (Ball d ∩ ball p r) v < ⊤ := by
  classical
  let U := Ball d
  let hopen := (isC2HolderDomain_euclidean_unitBall (d := d) σ).1
  obtain ⟨δ₀, hδ₀, hSolve⟩ := exists_unitBall_dirichlet_of_small_principal (ι := ι) hGT hd hσ hσ' hL
  obtain ⟨δ₁, hδ₁, hEst⟩ := exists_c2HolderNorm_unitBall_le_of_small_principal hGT hd hσ hσ'
  let δ := min (1 / 2) (min δ₀ δ₁)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₀ hδ₁)
  refine ⟨δ, hδ, ?_⟩
  intro V b c f v ha hb hc hc₀ hf hv hvc hEq p hp R hR h0
  let a (j k : Fin d) (x : E d) := ∑ l, V x l j * V x l k
  let b₀ (j : Fin d) (x : E d) := b x j
  let B := 1 + (∑ j, (c0HolderNorm σ U (b₀ j)).toReal) + (c0HolderNorm σ U c).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hba (j : Fin d) : c0HolderNorm σ U (b₀ j) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (hb j).ne]
    apply ENNReal.ofReal_le_ofReal
    have h := Finset.single_le_sum (f := fun j : Fin d => (c0HolderNorm σ U (b₀ j)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    dsimp [B]
    linarith [show 0 ≤ (c0HolderNorm σ U c).toReal from ENNReal.toReal_nonneg]
  have hca : c0HolderNorm σ U c ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hc.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  have ha₀ (j k : Fin d) : c0HolderNorm σ U (principalError V j k) < ⊤ :=
    (ha j k).trans_lt ENNReal.ofReal_lt_top
  have hcont (g : E d → ℝ) (hg : c0HolderNorm σ U g < ⊤) : ContinuousOn g U := by
    obtain ⟨v, hv, he, _⟩ := exists_c0HolderNorm_extension hσ hσ'.le hg
    exact hv.continuousOn.congr he.symm
  let i : Fin d := ⟨0, by omega⟩
  have hEll (x : E d) (hx : x ∈ U) : (1 / 2 : ℝ) ≤ ∑ l, (V x l i) ^ 2 := by
    have h := abs_le_supNorm_toReal_of_c0HolderNorm_lt_top (ha₀ i i) hx
    have hnorm : supNorm U (principalError V i i) ≤ ENNReal.ofReal δ := le_self_add.trans (ha i i)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    rw [ENNReal.toReal_ofReal hδ.le] at h'
    have hd := (abs_le.mp (h.trans h')).1
    simp only [principalError, ite_true, pow_two] at hd ⊢
    have hhalf : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hbi (x : E d) (hx : x ∈ U) : |b x i| ≤ B := by
    have h := abs_le_supNorm_toReal_of_c0HolderNorm_lt_top (hb i) hx
    have hnorm : supNorm U (b₀ i) ≤ ENNReal.ofReal B := le_self_add.trans (hba i)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    rw [ENNReal.toReal_ofReal hB] at h'
    exact h.trans h'
  have hδa₀ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδa₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hQa₀ i j := (ha i j).trans (ENNReal.ofReal_le_ofReal hδa₀)
  have hQa₁ i j := (ha i j).trans (ENNReal.ofReal_le_ofReal hδa₁)
  have hzero {g : E d → ℝ} (hgc : ContinuousOn g U) (hgn : c0HolderNorm σ U g < ⊤) :=
    hSolve V b c (fun j k => hcont _ (ha₀ j k)) (fun j => hcont _ (hb j))
      (hcont c hc) hQa₀ hb hc hc₀ ⟨i, 1 / 2, by norm_num, by norm_num, hEll⟩ hgc hgn
  have hSmooth {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :=
    exists_unitBall_solution_of_smooth_boundary hd hσ hσ' ha₀ hb hc hzero hf hg hgc
  obtain ⟨K, hK, hKest⟩ := hEst B hB
  have hcoord (u : E d → ℝ) (x : E d) :
      linearEllipticOperator V b c u x = coordinateEllipticOperator a b₀ c u x :=
    linearEllipticOperator_eq_coordinate V b c u x
  have hFull {u g : E d → ℝ} (hu : ContDiff ℝ 2 u) (hbdy : ∀ x ∈ frontier U, u x = 0)
      (hun : c2HolderNorm σ U u < ⊤) (he : EqOn (coordinateEllipticOperator a b₀ c u) g U) :
      c2HolderNorm σ U u ≤ ENNReal.ofReal K * (supNorm U u + c0HolderNorm σ U g) :=
    hKest hu.contDiffOn hu.continuous.continuousOn hbdy hun (principalError V) b₀ c hQa₁ hba hca
      (by
        intro x hx
        change laplacian u x + coordinateEllipticOperator (principalError V) b₀ c u x = g x
        rw [laplacian_add_coordinateEllipticOperator_principalError, hcoord, he hx])
  let Q := B + δ + 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have han (j k : Fin d) : c0HolderNorm σ U (a j k) ≤ ENNReal.ofReal Q := by
    let e : ℝ := if j = k then 1 else 0
    have he : a j k = principalError V j k + fun _ => e := by
      ext x
      simp only [a, principalError, Pi.add_apply, e, sub_add_cancel]
    have hE : |e| ≤ 1 := by dsimp [e]; split <;> norm_num
    rw [he]
    refine (c0HolderNorm_add_le _ _).trans ((add_le_add (ha j k)
      ((c0HolderNorm_const_le e).trans (ENNReal.ofReal_le_ofReal hE))).trans ?_)
    rw [← ENNReal.ofReal_add hδ.le zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by dsimp [Q]; linarith)
  have hbn (j : Fin d) : c0HolderNorm σ U (b₀ j) ≤ ENNReal.ofReal Q :=
    (hba j).trans (ENNReal.ofReal_le_ofReal (by dsimp [Q]; linarith))
  let R₀ := min 1 R / 2
  have hR₀ : 0 < R₀ := half_pos (lt_min zero_lt_one hR)
  have hR₀₁ : R₀ ≤ 1 := by dsimp [R₀]; linarith [min_le_left (1 : ℝ) R]
  have hR₀R : R₀ < R := by dsimp [R₀]; linarith [min_le_right (1 : ℝ) R]
  obtain ⟨C, hC, hCap⟩ := exists_c2HolderNorm_unitBall_cap_le hσ hσ'
    (frontier_subset_closure hp) hR₀ hR₀₁ hQ hM hK.le han hbn hFull
    (fun x {r} hr hr₁ => by
      obtain ⟨χ, hχ, hs, he, hb, _, h₁, h₂⟩ := hcut x hr hr₁
      exact ⟨χ, hχ, hs, he, hb, h₁, h₂⟩)
  let r₀ := R₀ / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  obtain ⟨χ, hχ, hχs, hχ₁, _, hχ₀, hχd, hχdd⟩ := hcut p hr₀ (by dsimp [r₀]; linarith)
  have hχc := (isCompact_closedBall p (r₀ / 2)).of_isClosed_subset (isClosed_tsupport χ) hχs
  let Aχ := M * r₀⁻¹ ^ 3
  have hAχ : 0 ≤ Aχ := by dsimp [Aχ]; positivity
  let D : ℝ := 2 * max 1 (((r₀ / 2) ^ σ)⁻¹) * (1 + 2 * d + 4 * (d : ℝ) * d) * Aχ * (d + 3) * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨r₀ / 4, by positivity, c2HolderNorm_unitBall_boundary_patch_lt_top hσ hσ' i
    (by norm_num) hB hEll hbi hc₀ hv hvc hEq hR₀ hR₀R h0 hSmooth hχ hχc
    (hχs.trans (closedBall_subset_ball (by dsimp [r₀]; linarith))) hχ₁ hD ?_⟩
  intro w hw hwn hw0 hwEq
  have hwEq' : EqOn (coordinateEllipticOperator a b₀ c w) 0 U := fun x hx => (hcoord w x).symm.trans (hwEq hx)
  let S := U ∩ ball p r₀
  have hws : c2HolderNorm σ S w < ⊤ := (c2HolderNorm_mono σ (subset_univ S) w).trans_lt hwn
  have hmono (g : E d → ℝ) : c0HolderNorm σ S g ≤ c0HolderNorm σ univ g :=
    add_le_add (supNorm_mono (subset_univ S) g) (holderSeminorm_mono σ (subset_univ S) g)
  have h := c2HolderNorm_mul_le_of_convex_support_gap hσ hσ' (half_pos hr₀)
    (hopen.inter isOpen_ball) (convex_radius_lt_one.inter (convex_ball p r₀))
    (hχ.of_le (by simp)) hw.contDiffOn hws
    (radius_support_gap_of_relative_ball hχs (show U ∩ ball p r₀ ⊆ S from subset_rfl))
    ENNReal.ofReal_lt_top ((hmono χ).trans hχ₀)
    (fun j => (hmono _).trans (hχd j)) (fun j k => (hmono _).trans (hχdd j k))
  refine h.trans ((mul_le_mul' le_rfl (hCap hw hwn hw0 hwEq')).trans_eq ?_)
  have hdim : ENNReal.ofReal (1 + 2 * d + 4 * (d : ℝ) * d) = (↑(1 + 2 * d + 4 * d * d) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  rw [← hdim]
  dsimp [D]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end LatticeProb.Analysis.Schauder
