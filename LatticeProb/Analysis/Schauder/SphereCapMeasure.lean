import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Upper bounds for spherical caps

Truncate the cone of a spherical cap to an annulus of thickness comparable
to the cap radius. Its volume is bounded by a ball of the same radius.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric MeasureTheory
open scoped Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A cap of radius `r` on the unit sphere has surface measure at most a
constant times `r ^ (dim E - 1)`. -/
theorem toSphere_real_ball_le (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (x : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    let n := Module.finrank ℝ E
    μ.toSphere.real (ball x r) ≤ (n : ℝ) * 2 ^ n * μ.real (ball 0 1) * r ^ (n - 1) := by
  let n := Module.finrank ℝ E
  let M := μ.real (ball (0 : E) 1)
  have hM : 0 ≤ M := measureReal_nonneg
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have : Nontrivial E := ⟨⟨(x : E), 0, by
    intro heq
    rw [heq, norm_zero] at hx
    exact zero_ne_one hx⟩⟩
  have hn : 0 < n := Module.finrank_pos
  by_cases hr1 : 1 ≤ r
  · have huniv : μ.toSphere.real (ball x r) ≤ μ.toSphere.real univ :=
      measureReal_mono (subset_univ _)
    rw [μ.toSphere_real_apply_univ] at huniv
    have hpow : (1 : ℝ) ≤ r ^ (n - 1) := one_le_pow₀ hr1
    have htwo : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    change μ.toSphere.real (ball x r) ≤ (n : ℝ) * 2 ^ n * M * r ^ (n - 1)
    calc
      _ ≤ (n : ℝ) * M := huniv
      _ ≤ (n : ℝ) * 2 ^ n * M :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) htwo) hM
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  let A := ball x r
  let P : Set E := Subtype.val '' A
  let C : Set E := Ioo (0 : ℝ) 1 • P
  let a := 1 - r
  let D : Set E := Ioo (0 : ℝ) a • P
  have ha : 0 < a := sub_pos.mpr (lt_of_not_ge hr1)
  have ha1 : a ≤ 1 := sub_le_self _ hr.le
  have hD : D ⊆ C := smul_subset_smul (Ioo_subset_Ioo le_rfl ha1) (Subset.rfl)
  have hDopen : IsOpen D := isOpen_Ioo.smul_sphere one_ne_zero (by simp) isOpen_ball
  have hC : C ⊆ ball (0 : E) 1 := by
    rintro _ ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, hz', mul_one]
    exact ht.2
  have hCfin : μ C ≠ ⊤ := (measure_mono hC).trans_lt measure_ball_lt_top |>.ne
  have hscale : D = a • C := by
    have haI : Ioo (0 : ℝ) a = a • Ioo (0 : ℝ) 1 := by
      simp [LinearOrderedField.smul_Ioo ha]
    dsimp only [D, C]
    rw [haI, smul_assoc]
  have hDr : μ.real D = a ^ n * μ.real C := by
    rw [hscale, Measure.real, μ.addHaar_smul_of_nonneg ha.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
    rfl
  have hshell : C \ D ⊆ ball (x : E) (2 * r) := by
    rintro y ⟨hy, hyD⟩
    obtain ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩ := hy
    have hta : a ≤ t := le_of_not_gt fun h => hyD ⟨t, ⟨ht.1, h⟩, z, ⟨z, hz, rfl⟩, rfl⟩
    have hzx : ‖(z : E) - (x : E)‖ < r := by
      simpa only [A, mem_ball, Subtype.dist_eq, dist_eq_norm] using hz
    have hshift : t • (z : E) - (x : E) = t • ((z : E) - (x : E)) + (t - 1) • (x : E) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [mem_ball, dist_eq_norm, hshift]
    calc
      _ ≤ ‖t • ((z : E) - (x : E))‖ + ‖(t - 1) • (x : E)‖ := norm_add_le _ _
      _ = t * ‖(z : E) - (x : E)‖ + (1 - t) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ht.2.le), hx, mul_one]; ring
      _ < t * r + (1 - t) := by linarith [mul_lt_mul_of_pos_left hzx ht.1]
      _ ≤ 2 * r := by nlinarith [mul_le_mul_of_nonneg_right ht.2.le hr.le]
  have hpow : a ^ n ≤ a := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hk, pow_succ]
    exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le ha1)
  have hmeasure : (1 - a ^ n) * μ.real C ≤ (2 * r) ^ n * M := by
    have h := measureReal_mono (μ := μ) hshell
    rw [measureReal_sdiff hD hDopen.measurableSet hCfin, hDr] at h
    have hBall : μ.real (ball (x : E) (2 * r)) = (2 * r) ^ n * M := by
      simp only [Measure.real, μ.addHaar_ball_of_pos _ (by positivity : 0 < 2 * r),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2 * r) _), M, n]
    rw [hBall] at h
    calc
      _ = μ.real C - a ^ n * μ.real C := by ring
      _ ≤ _ := h
  have hCbound : μ.real C ≤ 2 ^ n * M * r ^ (n - 1) := by
    apply (mul_le_mul_iff_right₀ hr).mp
    calc
      r * μ.real C ≤ (1 - a ^ n) * μ.real C :=
        mul_le_mul_of_nonneg_right (by dsimp [a] at hpow; linarith) measureReal_nonneg
      _ ≤ (2 * r) ^ n * M := hmeasure
      _ = _ := by
        have hpower : r ^ n = r ^ (n - 1) * r := by
          simpa only [Nat.sub_add_cancel hn] using (pow_succ r (n - 1))
        rw [mul_pow, hpower]
        ring
  change μ.toSphere.real A ≤ (n : ℝ) * 2 ^ n * M * r ^ (n - 1)
  rw [Measure.real, μ.toSphere_apply' measurableSet_ball, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  calc
    _ ≤ (n : ℝ) * (2 ^ n * M * r ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left hCbound (Nat.cast_nonneg _)
    _ = _ := by ring

end LatticeProb.Analysis.Schauder
