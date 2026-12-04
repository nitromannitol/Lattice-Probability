-- Ported from Divisible-Sandpile-Percolation, Sandpile/External/VarianceScaleProved.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.VarianceScale
import LatticeProb.Walk.GreenAndPotential.VarianceScale
import LatticeProb.Walk.GreenAndPotential.WindowD4
import LatticeProb.Walk.GreenAndPotential.Correlation

/-!
# The finite-time variance scale is proved

The finite-time variance scale is proved here.

`LatticeProb/Prob/CubeKilledStopping/VarianceScale.lean` states the random-walk estimates of
`ssec:green-estimates` as a `Prop`, the form in which a cited result is stated.
The shared library proves all three clauses for the simple
random walk, so the `Prop` is discharged here.  The `Prop` and its name are left
untouched, so no frozen statement changes, and every node carrying
`LatticeProb.CubeKilledStopping.VarianceScale` as a hypothesis becomes unconditional.

The only content is that this file's `heatKernel` and the library's `srwHeat`
are the same recursion written twice, once in the two-point form and once in the
translation-invariant form; they are identified by induction on the time.
Everything after that is `funext`, the shift invariance of a sum over the
lattice, and the fact that the variance and correlation rates of the two
developments are definitionally equal.
-/

open LatticeProb

/-- The paper's two-point heat kernel `LatticeProb.CubeKilledStopping.heatKernel` agrees with the library's
translation-invariant `LatticeProb.srwHeat`, by induction on the time using the same
nearest-neighbor recursion on both sides. -/
theorem LatticeProb.CubeKilledStopping.heatKernel_eq_srwHeat (d : ℕ) : ∀ (k : ℕ) (x y : LatticeProb.CubeKilledStopping.Site d),
    LatticeProb.CubeKilledStopping.heatKernel d k x y = LatticeProb.srwHeat d k (y - x) := by
  intro k
  induction k with
  | zero =>
      intro x y
      show (if x = y then (1 : ℝ) else 0) = LatticeProb.srwHeat d 0 (y - x)
      rw [LatticeProb.srwHeat_zero]
      by_cases h : x = y
      · rw [ite_eq_left h, ite_eq_left (by rw [h]; ring)]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h (by linear_combination -hc))]
  | succ k ih =>
      intro x y
      show (∑ i : Fin d, (LatticeProb.CubeKilledStopping.heatKernel d k (x + LatticeProb.unit i) y
            + LatticeProb.CubeKilledStopping.heatKernel d k (x - LatticeProb.unit i) y)) / (2 * (d : ℝ))
          = LatticeProb.srwHeat d (k + 1) (y - x)
      rw [LatticeProb.srwHeat_succ_eq_sum_dir]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (x + LatticeProb.unit i) y, ih (x - LatticeProb.unit i) y, Fintype.sum_bool]
      rw [LatticeProb.dirVec_eq_unit, LatticeProb.dirVec_eq_neg_unit]
      have h1 : y - (x + LatticeProb.unit i) = y - x + -LatticeProb.unit i := by ring
      have h2 : y - (x - LatticeProb.unit i) = y - x + LatticeProb.unit i := by ring
      rw [h1, h2]
      ring

/-- `LatticeProb.CubeKilledStopping.greenTime`, summed from the origin, agrees with the library's
`LatticeProb.srwGreen`, termwise via `heatKernel_eq_srwHeat`. -/
theorem LatticeProb.CubeKilledStopping.greenTime_eq_srwGreen (d t : ℕ) (y : LatticeProb.CubeKilledStopping.Site d) :
    LatticeProb.CubeKilledStopping.greenTime d t 0 y = LatticeProb.srwGreen d t y := by
  show (∑ k ∈ Finset.range t, LatticeProb.CubeKilledStopping.heatKernel d k 0 y) = LatticeProb.srwGreen d t y
  rw [LatticeProb.srwGreen]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [heatKernel_eq_srwHeat d k 0 y, sub_zero]

/-- The file's `varianceRate` and the library's `LatticeProb.varianceRate` are the same
`if`-chain on the dimension, definitionally. -/
theorem LatticeProb.CubeKilledStopping.varianceRate_eq (d t : ℕ) :
    LatticeProb.CubeKilledStopping.Variance.varianceRate d t = LatticeProb.varianceRate d t := rfl

/-- The first conjunct of `LatticeProb.CubeKilledStopping.VarianceScale`, discharged. -/
theorem LatticeProb.CubeKilledStopping.variance_clause_one :
    ∀ d : ℕ, 1 ≤ d →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ t : ℕ, 2 ≤ t →
          c * LatticeProb.CubeKilledStopping.Variance.varianceRate d t ≤
              ∑' y : LatticeProb.CubeKilledStopping.Site d, LatticeProb.CubeKilledStopping.greenTime d t 0 y ^ 2 ∧
            (∑' y : LatticeProb.CubeKilledStopping.Site d, LatticeProb.CubeKilledStopping.greenTime d t 0 y ^ 2) ≤
              C * LatticeProb.CubeKilledStopping.Variance.varianceRate d t := by
  intro d hd
  obtain ⟨c, C, hc, hC, h⟩ := LatticeProb.exists_tsum_srwGreen_sq_bounds (d := d) hd
  refine ⟨c, C, hc, hC, fun t ht => ?_⟩
  have hfun : (fun y : LatticeProb.CubeKilledStopping.Site d => LatticeProb.CubeKilledStopping.greenTime d t 0 y ^ 2)
      = fun y : LatticeProb.CubeKilledStopping.Site d => LatticeProb.srwGreen d t y ^ 2 := by
    funext y
    rw [greenTime_eq_srwGreen]
  rw [hfun, varianceRate_eq]
  exact h t ht

/-- The two-argument form of `greenTime_eq_srwGreen`: the paper's Green sum between
arbitrary sites `x` and `y` agrees with the library's translation-invariant `srwGreen`
evaluated at the difference `y - x`. -/
theorem LatticeProb.CubeKilledStopping.greenTime_eq_srwGreen' (d t : ℕ) (x y : LatticeProb.CubeKilledStopping.Site d) :
    LatticeProb.CubeKilledStopping.greenTime d t x y = LatticeProb.srwGreen d t (y - x) := by
  show (∑ k ∈ Finset.range t, LatticeProb.CubeKilledStopping.heatKernel d k x y) = LatticeProb.srwGreen d t (y - x)
  rw [LatticeProb.srwGreen]
  exact Finset.sum_congr rfl fun k _ => heatKernel_eq_srwHeat d k x y

/-- The file's `windowKernel` (a finite time-window sum of the two-point heat kernel)
agrees with the library's translation-invariant `LatticeProb.srwWindow`. -/
theorem LatticeProb.CubeKilledStopping.windowKernel_eq_srwWindow (m n : ℕ) (x z : LatticeProb.CubeKilledStopping.Site 4) :
    LatticeProb.CubeKilledStopping.Variance.windowKernel m n x z = LatticeProb.srwWindow 4 m n (z - x) := by
  rw [LatticeProb.CubeKilledStopping.Variance.windowKernel, LatticeProb.srwWindow]
  exact Finset.sum_congr rfl fun k _ => heatKernel_eq_srwHeat 4 k x z

/-- Summing `g` over `z - x` for `z` ranging over the lattice is the same as summing `g`
directly, by the library's shift invariance `LatticeProb.tsum_shift`. -/
theorem LatticeProb.CubeKilledStopping.tsum_shift_sub {d : ℕ} (x : LatticeProb.CubeKilledStopping.Site d) (g : LatticeProb.CubeKilledStopping.Site d → ℝ) :
    ∑' z : LatticeProb.CubeKilledStopping.Site d, g (z - x) = ∑' y : LatticeProb.CubeKilledStopping.Site d, g y := by
  have h := LatticeProb.tsum_shift (-x) g
  simpa [sub_eq_add_neg] using h

/-- The file's `corrRate` and the library's `LatticeProb.corrRate` are the same `if`-chain
on the dimension, definitionally. -/
theorem LatticeProb.CubeKilledStopping.corrRate_eq (d m n : ℕ) :
    LatticeProb.CubeKilledStopping.Variance.corrRate d m n = LatticeProb.corrRate d m n := rfl

/-- The random-walk estimates of `ssec:green-estimates`, `eq:Qt-table`,
`eq:corr-bound` and the four dimension-four window displays, proved rather than
assumed. -/
theorem LatticeProb.CubeKilledStopping.varianceScale : LatticeProb.CubeKilledStopping.VarianceScale
:= by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨c, C, hc, hC, h⟩ := LatticeProb.exists_tsum_srwGreen_sq_bounds (d := d) hd
    refine ⟨c, C, hc, hC, fun t ht => ?_⟩
    have hfun : (fun y : LatticeProb.CubeKilledStopping.Site d => LatticeProb.CubeKilledStopping.greenTime d t 0 y ^ 2)
        = fun y : LatticeProb.CubeKilledStopping.Site d => LatticeProb.srwGreen d t y ^ 2 := by
      funext y; rw [greenTime_eq_srwGreen]
    rw [hfun, varianceRate_eq]
    exact h t ht
  · intro d hd hd4
    obtain ⟨C, hC, h⟩ := LatticeProb.exists_tsum_srwGreen_mul_le (d := d) hd hd4
    refine ⟨C, hC, fun m n hm hmn => ?_⟩
    have hfun : (fun x : LatticeProb.CubeKilledStopping.Site d =>
          LatticeProb.CubeKilledStopping.greenTime d m 0 x * LatticeProb.CubeKilledStopping.greenTime d n 0 x)
        = fun x : LatticeProb.CubeKilledStopping.Site d => LatticeProb.srwGreen d m x * LatticeProb.srwGreen d n x := by
      funext x; rw [greenTime_eq_srwGreen, greenTime_eq_srwGreen]
    have hfm : (fun x : LatticeProb.CubeKilledStopping.Site d => LatticeProb.CubeKilledStopping.greenTime d m 0 x ^ 2)
        = fun x : LatticeProb.CubeKilledStopping.Site d => LatticeProb.srwGreen d m x ^ 2 := by
      funext x; rw [greenTime_eq_srwGreen]
    have hfn : (fun x : LatticeProb.CubeKilledStopping.Site d => LatticeProb.CubeKilledStopping.greenTime d n 0 x ^ 2)
        = fun x : LatticeProb.CubeKilledStopping.Site d => LatticeProb.srwGreen d n x ^ 2 := by
      funext x; rw [greenTime_eq_srwGreen]
    rw [hfun, hfm, hfn, corrRate_eq]
    exact h m n hm hmn
  · obtain ⟨C₁, hC₁, hwin⟩ := LatticeProb.exists_tsum_srwWindow_sq_le
    obtain ⟨C₂, hC₂, hfull⟩ := LatticeProb.exists_tsum_srwGreen_four_sq_le
    refine ⟨max (max C₁ C₂) (max (2 * LatticeProb.diagConst 4) (1 + 2 * LatticeProb.diagConst 4)),
      lt_of_lt_of_le hC₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_, ?_⟩
    · intro m n hm hmn x
      constructor
      · have hfun : (fun z : LatticeProb.CubeKilledStopping.Site 4 =>
              LatticeProb.CubeKilledStopping.Variance.windowKernel m n x z ^ 2)
            = fun z : LatticeProb.CubeKilledStopping.Site 4 => LatticeProb.srwWindow 4 m n (z - x) ^ 2 := by
          funext z; rw [windowKernel_eq_srwWindow]
        rw [hfun, tsum_shift_sub x (fun y => LatticeProb.srwWindow 4 m n y ^ 2)]
        refine le_trans (hwin m n hm hmn.le) ?_
        have hlog : (0 : ℝ) ≤ Real.log (((n : ℝ) + 2) / ((m : ℝ) + 2)) := by
          refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn.le
          linarith
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      · intro z
        rw [windowKernel_eq_srwWindow]
        refine le_trans (LatticeProb.srwWindow_le hm n _) ?_
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        refine div_le_div_of_nonneg_right ?_ hmpos.le
        exact le_trans (le_max_left _ _) (le_max_right _ _)
    · intro n hn x
      constructor
      · have hfun : (fun z : LatticeProb.CubeKilledStopping.Site 4 => LatticeProb.CubeKilledStopping.greenTime 4 n x z ^ 2)
            = fun z : LatticeProb.CubeKilledStopping.Site 4 => LatticeProb.srwGreen 4 n (z - x) ^ 2 := by
          funext z; rw [greenTime_eq_srwGreen']
        rw [hfun, tsum_shift_sub x (fun y => LatticeProb.srwGreen 4 n y ^ 2)]
        refine le_trans (hfull n hn) ?_
        have hlog : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
          refine Real.log_nonneg ?_
          have : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith
        refine mul_le_mul_of_nonneg_right ?_ hlog
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · intro z
        rw [greenTime_eq_srwGreen']
        refine le_trans (LatticeProb.srwGreen_four_le n _) ?_
        exact le_trans (le_max_right _ _) (le_max_right _ _)
