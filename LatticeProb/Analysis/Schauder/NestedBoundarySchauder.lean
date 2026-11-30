import LatticeProb.Analysis.Elliptic.HolderBallInterpolation
import LatticeProb.Analysis.Elliptic.HolderPolynomialInterpolation
import LatticeProb.Analysis.Schauder.NestedSchauderAbsorption
import LatticeProb.Analysis.Schauder.NestedSchauderCutoffStep

/-!
# A local homogeneous Schauder estimate near the boundary of a ball

The relative balls increase toward a fixed cap. Interpolation makes
the wider norm error small enough to sum the geometric losses.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal ContDiff

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

/-- The homogeneous local estimate on a fixed smaller cap of the unit ball. -/
theorem exists_c2HolderNorm_unitBall_cap_le {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {p : E d} (hp : p ∈ closure (Ball d)) {R A M K : ℝ}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {a : Fin d → Fin d → E d → ℝ} {b : Fin d → E d → ℝ} {c : E d → ℝ}
    (ha : ∀ i j, c0HolderNorm σ (Ball d) (a i j) ≤ ENNReal.ofReal A)
    (hb : ∀ i, c0HolderNorm σ (Ball d) (b i) ≤ ENNReal.ofReal A)
    (hest : ∀ {u g : E d → ℝ}, ContDiff ℝ 2 u → (∀ x ∈ frontier (Ball d), u x = 0) →
      c2HolderNorm σ (Ball d) u < ⊤ → EqOn (coordinateEllipticOperator a b c u) g (Ball d) →
      c2HolderNorm σ (Ball d) u ≤ ENNReal.ofReal K * (supNorm (Ball d) u + c0HolderNorm σ (Ball d) g))
    (hcut : ∀ (p : E d) {r : ℝ}, 0 < r → r ≤ 1 → ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : E d → ℝ}, ContDiff ℝ 2 w → c2HolderNorm σ univ w < ⊤ →
      (∀ x ∈ frontier (Ball d) ∩ ball p R, w x = 0) →
      EqOn (coordinateEllipticOperator a b c w) 0 (Ball d) →
      c2HolderNorm σ (Ball d ∩ ball p (R / 4)) w ≤ ENNReal.ofReal C * supNorm (Ball d) w := by
  let U := Ball d
  have hopen : IsOpen U := (isC2HolderDomain_euclidean_unitBall σ).1
  let T (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hT (n : ℕ) : 0 < T n := pow_pos (by norm_num) _
  have hT₁ (n : ℕ) : T n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let D (n : ℕ) := R / 2 - (R / 4) * T n
  let r (n : ℕ) := (R / 8) * T n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hT₁ n) (show 0 ≤ R / 8 by positivity)
    dsimp only [r]
    linarith
  have hDmin (n : ℕ) : R / 4 ≤ D n := by
    have h := mul_le_mul_of_nonneg_left (hT₁ n) (show 0 ≤ R / 4 by positivity)
    dsimp only [D]
    linarith
  have hDmax (n : ℕ) : D n < R / 2 := by dsimp only [D]; exact sub_lt_self _ (by positivity)
  have hDstep (n : ℕ) : D (n + 1) = D n + r n := by
    dsimp only [D, r, T]
    rw [pow_succ]
    ring
  let S (n : ℕ) := U ∩ ball p (D n)
  have hS (n : ℕ) : IsOpen (S n) := hopen.inter isOpen_ball
  have hSc (n : ℕ) : Convex ℝ (S n) := convex_radius_lt_one.inter (convex_ball _ _)
  have hS₀ : S 0 = U ∩ ball p (R / 4) := by
    have he : D 0 = R / 4 := by dsimp [D, T]; ring
    simp only [S, he]
  obtain ⟨q, hqB, hqU⟩ := _root_.mem_closure_iff.mp hp (ball p (R / 4)) isOpen_ball
    (mem_ball_self (by positivity : 0 < R / 4))
  have hq : q ∈ S 0 := by rw [hS₀]; exact ⟨hqU, hqB⟩
  obtain ⟨l, hl, hlS⟩ := Metric.mem_nhds_iff.mp ((hS 0).mem_nhds hq)
  have hball (n : ℕ) : closedBall q (l / 2) ⊆ S n :=
    ((closedBall_subset_ball (half_lt_self hl)).trans hlS).trans
      (by rw [hS₀]; exact inter_subset_inter_right _ (ball_subset_ball (hDmin n)))
  have hdist (n : ℕ) (y : E d) (hy : y ∈ S n) : ‖y - q‖ ≤ 2 := by
    have hy' : radius y < 1 := hy.1
    have hq' : radius q < 1 := hqU
    have h₁ := (pi_norm_le_radius y).trans hy'.le
    have h₂ := (pi_norm_le_radius q).trans hq'.le
    exact (norm_sub_le y q).trans (by linarith)
  obtain ⟨F, P, hF, hP, hinterp⟩ := exists_c0HolderNorm_lower_order_le_polynomial (d := d)
    hσ hσ' (half_pos hl) (show (0 : ℝ) ≤ 2 by norm_num)
  let D₀ : ℝ := 12 * (1 + d + 2 * (d : ℝ) ^ 2) * K
  let B : ℝ := 4 * (3 * (d : ℝ) ^ 2 + d) * A * M
  let D₁ := D₀ * B
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₁ : 0 ≤ D₁ := mul_nonneg hD₀ hB
  obtain ⟨G, hG, hparam⟩ := exists_interpolation_parameter_for_cutoff_step hF.le hP hD₀ hD₁
  let q₀ := 5 + 5 * P
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  let ρ := (2 : ℝ) ^ q₀
  have hρ : 1 ≤ ρ := Real.one_le_rpow (by norm_num) hq₀
  let θ : ℝ := 1 / (2 * ρ)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := (div_le_one (by positivity : 0 < 2 * ρ)).mpr (by linarith)
  let C := G * θ ^ (-P) * (R / 8) ^ (-q₀)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hscale (n : ℕ) : (r n) ^ (-q₀) = (R / 8) ^ (-q₀) * ρ ^ n := by
    dsimp only [r, T, ρ]
    rw [Real.mul_rpow (by positivity : 0 ≤ R / 8) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      mul_comm (↑n : ℝ) (-q₀), Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      Real.rpow_natCast, Real.rpow_neg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), inv_inv]
  refine ⟨2 * C, by positivity, ?_⟩
  intro w hw hwn hwbd hwEq
  let N (n : ℕ) := c2HolderNorm σ (S n) w
  let M₀ := supNorm U w
  have hN (n : ℕ) : N n < ⊤ :=
    (c2HolderNorm_mono σ (subset_univ _) w).trans_lt hwn
  have hM₀ : M₀ < ⊤ := (supNorm_mono (subset_univ _) w).trans_lt
    (supNorm_le_c2HolderNorm.trans_lt hwn)
  have hstep (n : ℕ) : (N n).toReal ≤ C * M₀.toReal * ρ ^ n + θ * (N (n + 1)).toReal := by
    obtain ⟨ε, hε, hε₁, hcoef, herr⟩ := hparam (hr n) (hr₁ n) hθ hθ₁
    obtain ⟨h₀, h₁⟩ := hinterp (hS (n + 1)) (hSc (n + 1)) (hball (n + 1)) (hdist (n + 1))
      hε hε₁ hw.contDiffOn (hN (n + 1))
    let J := ENNReal.ofReal (F * ε ^ (-P)) * M₀ + ENNReal.ofReal ε * N (n + 1)
    have hJ : J < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₀, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hN (n + 1))⟩
    have hrestrict : supNorm (S (n + 1)) w ≤ M₀ := supNorm_mono inter_subset_left w
    have h₀' := h₀.trans (add_le_add (mul_le_mul' le_rfl hrestrict) le_rfl)
    have h₁' (i : Fin d) := (h₁ i).trans (add_le_add (mul_le_mul' le_rfl hrestrict) le_rfl)
    have hrel (x : E d) (hx : x ∈ S n) : U ∩ ball x (r n) ⊆ S (n + 1) := by
      intro y hy
      refine ⟨hy.1, mem_ball.mpr ?_⟩
      have h := dist_triangle y x p
      rw [hDstep]
      linarith [mem_ball.mp hy.2, mem_ball.mp hx.2]
    have hbdy (x : E d) (hx : x ∈ S n) (y : E d)
        (hy : y ∈ frontier U ∩ closedBall x (r n / 2)) : w y = 0 := by
      apply hwbd y
      refine ⟨hy.1, mem_ball.mpr ?_⟩
      have h := dist_triangle y x p
      have hcap := hDmax (n + 1)
      rw [hDstep] at hcap
      linarith [mem_closedBall.mp hy.2, mem_ball.mp hx.2, (hr n).le]
    have h := c2HolderNorm_le_of_relative_cutoff_step hσ hσ' hopen
      (S := S n) (T := S (n + 1)) inter_subset_left inter_subset_left hA hM hK (hr n) (hr₁ n)
      hrel ha hb hest (fun x _ => hcut x (hr n) (hr₁ n)) hw hwn hbdy hwEq hJ h₀' h₁'
    have hreal : (N n).toReal ≤
        (D₀ * (r n)⁻¹ + D₁ * (r n)⁻¹ ^ 5 * F * ε ^ (-P)) * M₀.toReal +
          (D₁ * (r n)⁻¹ ^ 5 * ε) * (N (n + 1)).toReal := by
      change N n ≤ ENNReal.ofReal (D₀ * (r n)⁻¹) *
        (M₀ + ENNReal.ofReal (B * (r n)⁻¹ ^ 4) * J) at h
      have he : ENNReal.ofReal (D₀ * (r n)⁻¹) * (M₀ + ENNReal.ofReal (B * (r n)⁻¹ ^ 4) * J) =
          ENNReal.ofReal ((D₀ * (r n)⁻¹ + D₁ * (r n)⁻¹ ^ 5 * F * ε ^ (-P)) * M₀.toReal +
            (D₁ * (r n)⁻¹ ^ 5 * ε) * (N (n + 1)).toReal) := by
        dsimp only [J]
        conv_lhs => rw [← ENNReal.ofReal_toReal hM₀.ne, ← ENNReal.ofReal_toReal (hN (n + 1)).ne]
        repeat' first | rw [← ENNReal.ofReal_mul (by positivity)] | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [D₁]
        ring
      rw [he] at h
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rwa [ENNReal.toReal_ofReal (by positivity)] at hh
    refine hreal.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right herr ENNReal.toReal_nonneg)) |>.trans_eq ?_
    rw [hscale]
    dsimp only [C]
    ring
  have hbounded (n : ℕ) : (N n).toReal ≤ (c2HolderNorm σ univ w).toReal :=
    ENNReal.toReal_mono hwn.ne (c2HolderNorm_mono σ (subset_univ _) w)
  have h := le_of_nested_errors (a := fun n => (N n).toReal) (by positivity : 0 ≤ C * M₀.toReal)
    ENNReal.toReal_nonneg hρ hbounded hstep
  change c2HolderNorm σ (U ∩ ball p (R / 4)) w ≤ ENNReal.ofReal (2 * C) * M₀
  rw [← hS₀]
  change N 0 ≤ ENNReal.ofReal (2 * C) * M₀
  rw [← ENNReal.ofReal_toReal hM₀.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal (hN 0).ne]
  apply ENNReal.ofReal_le_ofReal
  convert h using 1
  ring

end LatticeProb.Analysis.Schauder
