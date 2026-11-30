import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.HolderCutoffCommutator
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderLocalToGlobal
import LatticeProb.Analysis.Elliptic.HolderCutoffV2

/-!
# One localized Schauder step

A cutoff supported in half of a relative ball lets the zero-boundary
estimate be applied on the full domain. The commutator is controlled
by lower-order norms on the wider patch.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal ContDiff

variable {d : ℕ}

private theorem c0HolderNorm_mono_set {σ : ℝ} {S T : Set (E d)} (hST : S ⊆ T) (f : E d → ℝ) :
    c0HolderNorm σ S f ≤ c0HolderNorm σ T f :=
  add_le_add (supNorm_mono hST f) (holderSeminorm_mono σ hST f)

/-- A quantitative cutoff and a zero-boundary model estimate bound the
local second-order norm in terms of the wider lower-order norm. -/
theorem c2HolderNorm_le_of_relative_cutoff_step {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U S T : Set (E d)} (hU : IsOpen U) (hSU : S ⊆ U) (hTU : T ⊆ U)
    {a : Fin d → Fin d → E d → ℝ} {b : Fin d → E d → ℝ} {c w : E d → ℝ}
    {A M K r : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (_hK : 0 ≤ K)
    (hr : 0 < r) (hr₁ : r ≤ 1)
    (hballs : ∀ p ∈ S, U ∩ ball p r ⊆ T)
    (ha : ∀ i j, c0HolderNorm σ U (a i j) ≤ ENNReal.ofReal A)
    (hb : ∀ i, c0HolderNorm σ U (b i) ≤ ENNReal.ofReal A)
    (hest : ∀ {u g : E d → ℝ}, ContDiff ℝ 2 u → (∀ x ∈ frontier U, u x = 0) →
      c2HolderNorm σ U u < ⊤ → EqOn (coordinateEllipticOperator a b c u) g U →
      c2HolderNorm σ U u ≤ ENNReal.ofReal K * (supNorm U u + c0HolderNorm σ U g))
    (hcut : ∀ p ∈ S, ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)))
    (hw : ContDiff ℝ 2 w) (hwn : c2HolderNorm σ univ w < ⊤)
    (hwbd : ∀ p ∈ S, ∀ x ∈ frontier U ∩ closedBall p (r / 2), w x = 0)
    (hwEq : EqOn (coordinateEllipticOperator a b c w) 0 U)
    {N : ℝ≥0∞} (hN : N < ⊤) (hw₀ : c0HolderNorm σ T w ≤ N)
    (hw₁ : ∀ j, c0HolderNorm σ T (partialDeriv j w) ≤ N) :
    c2HolderNorm σ S w ≤
      ENNReal.ofReal ((12 * (1 + d + 2 * (d : ℝ) ^ 2) * K) * r⁻¹) *
        (supNorm U w + ENNReal.ofReal ((4 * (3 * (d : ℝ) ^ 2 + d) * A * M) * r⁻¹ ^ 4) * N) := by
  let Y : ℝ := (3 * (d : ℝ) ^ 2 + d) * A * M
  let Y' := 4 * Y
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hY' : 0 ≤ Y' := by dsimp [Y']; positivity
  let C := ENNReal.ofReal (Y' * r⁻¹ ^ 4)
  let Q := ENNReal.ofReal K * (supNorm U w + C * N)
  have hB (p : E d) (hp : p ∈ S) : c2HolderNorm σ (U ∩ ball p (r / 4)) w ≤ Q := by
    obtain ⟨χ, hχ, hχs, hχlocal, hχ01, hχ₁, hχ₂⟩ := hcut p hp
    have hχc : HasCompactSupport χ :=
      (isCompact_closedBall p (r / 2)).of_isClosed_subset (isClosed_tsupport χ) hχs
    let z := χ * w
    let g := (∑ j, cutoffDriftCoefficient a χ j * partialDeriv j w) + cutoffValueCoefficient a b χ * w
    have hz : ContDiff ℝ 2 z := (hχ.of_le (by simp)).mul hw
    have hzbd (x : E d) (hx : x ∈ frontier U) : z x = 0 := by
      by_cases hs : x ∈ tsupport χ
      · simp only [z, Pi.mul_apply, hwbd p hp x ⟨hx, hχs hs⟩, mul_zero]
      · simp only [z, Pi.mul_apply, image_eq_zero_of_notMem_tsupport hs, zero_mul]
    have hzEq : EqOn (coordinateEllipticOperator a b c z) g U := by
      intro x hx
      rw [coordinateEllipticOperator_mul a b c (hχ.of_le (by simp)).contDiffAt hw.contDiffAt,
        hwEq hx]
      simp only [Pi.zero_apply, mul_zero, zero_add, g]
    obtain ⟨D, _, hD⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' χ hχ hχc
    have hzn : c2HolderNorm σ U z < ⊤ :=
      (c2HolderNorm_mono σ (subset_univ U) z).trans_lt
        ((hD w hw hwn).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwn))
    have hgz : ∀ x, x ∉ tsupport χ → g x = 0 :=
      fun x hx => cutoff_commutator_eq_zero_of_notMem_tsupport a b hx
    have hgap : ∀ x ∈ U, x ∉ T → ∀ y ∈ U, y ∈ tsupport χ →
        r / 2 ≤ LatticeProb.Euclidean.Lattice.radius (x - y) :=
      radius_support_gap_of_relative_ball hχs (hballs p hp)
    have hxzero (x : E d) (hx : x ∈ U) (hxT : x ∉ T) : g x = 0 := by
      apply hgz x
      intro hs
      exact hxT (hballs p hp ⟨hx, closedBall_subset_ball (half_lt_self hr) (hχs hs)⟩)
    have hgt : c0HolderNorm σ T g ≤ ENNReal.ofReal (Y * r⁻¹ ^ 3) * N := by
      have h := c0HolderNorm_cutoff_commutator_le a b χ w
        (fun i j => (c0HolderNorm_mono_set hTU _).trans (ha i j))
        (fun j => (c0HolderNorm_mono_set hTU _).trans (hb j))
        (fun j => (c0HolderNorm_mono_set (subset_univ T) _).trans (hχ₁ j))
        (fun i j => (c0HolderNorm_mono_set (subset_univ T) _).trans (hχ₂ i j)) hw₀ hw₁
      refine h.trans_eq ?_
      have hd : (3 * (d : ℝ≥0∞) * d + d) = ENNReal.ofReal (3 * (d : ℝ) ^ 2 + d) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        norm_num
        ring
      rw [hd, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp [Y]
      ring
    have hgU : c0HolderNorm σ U g ≤ C * N := by
      refine (c0HolderNorm_le_of_support_gap hσ.le (half_pos hr) hxzero
        (fun x hx hxT y hy hgy => by
          have hys : y ∈ tsupport χ := by
            by_contra h
            exact hgy (hgz y h)
          exact hgap x hx hxT y hy hys)
        (hgt.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))).trans ?_
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (support_gap_factor_le hσ.le hσ'.le hr hr₁)) hgt).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp [C, Y']
      ring
    have hzs : supNorm U z ≤ supNorm U w := by
      refine iSup_le fun x => iSup_le fun hx => le_iSup_of_le x (le_iSup_of_le hx ?_)
      apply ENNReal.ofReal_le_ofReal
      rw [show z x = χ x * w x by rfl, abs_mul, abs_of_nonneg (hχ01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2
    have he : EqOn w z (U ∩ ball p (r / 4)) := by
      intro x hx
      simp only [z, Pi.mul_apply, hχlocal x hx.2, one_mul]
    rw [c2HolderNorm_congr_on_open (hU.inter isOpen_ball) σ he]
    exact (c2HolderNorm_mono σ inter_subset_left z).trans
      ((hest hz hzbd hzn hzEq).trans (mul_le_mul' le_rfl (add_le_add hzs hgU)))
  have h := c2HolderNorm_le_of_centered_ball_bounds hσ hσ' (by positivity : 0 < r / 4)
    (by linarith : r / 4 ≤ 1) hSU w Q hB
  refine h.trans_eq ?_
  have hcoef : (3 * (1 + d + 2 * (d : ℝ) ^ 2) / (r / 4)) * K =
      (12 * (1 + d + 2 * (d : ℝ) ^ 2) * K) * r⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    ring
  have hYeq : Y' = 4 * (3 * (d : ℝ) ^ 2 + d) * A * M := by dsimp [Y', Y]; ring
  change ENNReal.ofReal _ * (ENNReal.ofReal K * (supNorm U w + C * N)) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoef]
  simp only [C, hYeq]

end LatticeProb.Analysis.Schauder
