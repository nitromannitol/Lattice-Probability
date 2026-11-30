/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneBGridRadius at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartB.SquareRing

 








set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

def partBGridRadius (R : ℝ) : ℤ := ⌈(9 / 8 : ℝ) * R⌉

def partBSquareGauge (z : ℂ) : ℝ := max |z.re| |z.im|

theorem partB_squareGauge_continuous : Continuous partBSquareGauge := by
  unfold partBSquareGauge
  exact (Complex.continuous_re.abs).max (Complex.continuous_im.abs)

theorem partB_grid_radius_bounds {R : ℝ} (hR : 24 ≤ R) :
    R + 1 < (partBGridRadius R : ℝ) ∧
    (partBGridRadius R : ℝ) + 2 ≤ (5 / 4 : ℝ) * R := by
  have hlo : (9 / 8 : ℝ) * R ≤ (partBGridRadius R : ℝ) :=
    Int.le_ceil _
  have hhi : (partBGridRadius R : ℝ) < (9 / 8 : ℝ) * R + 1 :=
    Int.ceil_lt_add_one _
  constructor <;> dsimp [partBGridRadius] at * <;> linarith

theorem partB_grid_buffer_inner {R : ℝ} (hR : 24 ≤ R) :
    (17 / 16 : ℝ) * R ≤ (partBGridRadius R : ℝ) - 1 := by
  have hlo : (9 / 8 : ℝ) * R ≤ (partBGridRadius R : ℝ) :=
    Int.le_ceil _
  linarith

 


theorem partB_crossing_hits_grid_square
    {R : ℝ} (hR : 24 ≤ R) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hstart : ‖γ 0‖ = R) (hend : ‖γ 1‖ = 2 * R) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      partBSquareGauge (γ t) = (partBGridRadius R : ℝ) := by
  let m : ℝ := partBGridRadius R
  have hb := partB_grid_radius_bounds hR
  have hm0 : 0 < m := by dsimp [m]; linarith [hb.1]
  have hR0 : 0 < R := by linarith
  have hbegin : partBSquareGauge (γ 0) ≤ m := by
    unfold partBSquareGauge
    apply max_le
    · exact (Complex.abs_re_le_norm _).trans (by rw [hstart]; linarith [hb.1])
    · exact (Complex.abs_im_le_norm _).trans (by rw [hstart]; linarith [hb.1])
  have hend' : m ≤ partBSquareGauge (γ 1) := by
    by_contra hnot
    have hmax : partBSquareGauge (γ 1) ≤ m := le_of_lt (not_le.mp hnot)
    have hre : |(γ 1).re| ≤ m := (max_le_iff.mp hmax).1
    have him : |(γ 1).im| ≤ m := (max_le_iff.mp hmax).2
    have hsqr : ‖γ 1‖ ^ 2 = (γ 1).re ^ 2 + (γ 1).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre2 : (γ 1).re ^ 2 ≤ m ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hre)
        (add_nonneg (abs_nonneg (γ 1).re) hm0.le), sq_abs (γ 1).re]
    have him2 : (γ 1).im ^ 2 ≤ m ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr him)
        (add_nonneg (abs_nonneg (γ 1).im) hm0.le), sq_abs (γ 1).im]
    have hm2 : m ^ 2 ≤ ((5 / 4 : ℝ) * R) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2)
        (add_nonneg hm0.le (by positivity : 0 ≤ (5 / 4 : ℝ) * R))]
    nlinarith [sq_pos_of_pos hR0]
  have hcont : ContinuousOn (partBSquareGauge ∘ γ) (Set.Icc 0 1) :=
    partB_squareGauge_continuous.comp_continuousOn hγ
  obtain ⟨t, ht, hval⟩ :=
    intermediate_value_Icc zero_le_one hcont ⟨hbegin, hend'⟩
  exact ⟨t, ht, hval⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
