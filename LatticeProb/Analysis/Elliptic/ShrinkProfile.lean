import Mathlib

/-!
# A smooth shrinking profile

For the approximation of a function vanishing on the boundary by functions with compact support
(Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed.,
Springer 1983, §7.5, p. 154) one truncates the function near the level `0`. The truncation used
here is the smooth map `t ↦ t θ(t / ε)`, where `θ` is a smooth profile equal to `0` on `[-1, 1]`
and to `1` outside `(-2, 2)`. It vanishes on `[-ε, ε]`, has a derivative bounded independently of
`ε`, has derivative `1` where `|t| > 2 ε`, and differs from the identity by at most `2 ε`.
-/

namespace LatticeProb.Elliptic.WeakDirichlet

open scoped ContDiff

/-- A smooth profile `θ : ℝ → [0, 1]` equal to `0` on `[-1, 1]` and to `1` where `|s| ≥ 2`. -/
theorem exists_shrink_profile :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ s, θ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s, |s| ≤ 1 → θ s = 0) ∧ (∀ s, 2 ≤ |s| → θ s = 1) := by
  obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rIn = 1 ∧ φ.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  refine ⟨fun s => 1 - φ s, contDiff_const.sub φ.contDiff, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · exact ⟨sub_nonneg.2 φ.le_one, sub_le_self _ φ.nonneg⟩
  · have h : φ s = 1 := by
      apply φ.one_of_mem_closedBall
      rw [hφ1, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hs
    simp [h]
  · have h : φ s = 0 := by
      apply φ.zero_of_le_dist
      rw [hφ2, Real.dist_eq, sub_zero]
      exact hs
    simp [h]

/-- The shrunk identity `t ↦ t θ(t / ε)`. -/
noncomputable def shrink (θ : ℝ → ℝ) (ε t : ℝ) : ℝ := t * θ (t / ε)

/-- `t θ(t / ε)` is smooth. -/
theorem contDiff_shrink {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shrink θ ε) :=
  contDiff_id.mul (hθ.comp (contDiff_id.div_const ε))

/-- The shrunk identity vanishes at `0`. -/
theorem shrink_zero (θ : ℝ → ℝ) (ε : ℝ) : shrink θ ε 0 = 0 := by
  simp [shrink]

/-- The derivative of the shrunk identity. -/
theorem hasDerivAt_shrink {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (ε t : ℝ) :
    HasDerivAt (shrink θ ε) (θ (t / ε) + t / ε * deriv θ (t / ε)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) t := (hasDerivAt_id' t).div_const ε
  have h2 : HasDerivAt (fun s : ℝ => θ (s / ε)) (deriv θ (t / ε) * (1 / ε)) t :=
    (hθ (t / ε)).hasDerivAt.comp t h1
  have h3 := (hasDerivAt_id' t).mul h2
  unfold shrink
  convert h3 using 1
  ring

/-- `θ` has zero derivative where it vanishes on a neighbourhood. -/
theorem deriv_eq_zero_of_abs_lt {θ : ℝ → ℝ} (hθ0 : ∀ s, |s| ≤ 1 → θ s = 0) {s : ℝ}
    (hs : |s| < 1) : deriv θ s = 0 := by
  have h : θ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hs] with x hx using hθ0 x (le_of_lt hx)
  rw [h.deriv_eq]
  simp

/-- `θ` has zero derivative where it equals `1` on a neighbourhood. -/
theorem deriv_eq_zero_of_two_lt_abs {θ : ℝ → ℝ} (hθ1 : ∀ s, 2 ≤ |s| → θ s = 1) {s : ℝ}
    (hs : 2 < |s|) : deriv θ s = 0 := by
  have h : θ =ᶠ[nhds s] fun _ => (1 : ℝ) := by
    have hopen : IsOpen {x : ℝ | 2 < |x|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hs] with x hx using hθ1 x (le_of_lt hx)
  rw [h.deriv_eq]
  simp

/-- The shrunk identity and its derivative vanish on `(-ε, ε)`. -/
theorem shrink_eq_zero_of_abs_lt {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθ0 : ∀ s, |s| ≤ 1 → θ s = 0) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : |t| < ε) :
    shrink θ ε t = 0 ∧ deriv (shrink θ ε) t = 0 := by
  have hs : |t / ε| < 1 := by
    rw [abs_div, abs_of_pos hε, div_lt_one hε]
    exact ht
  have h1 : θ (t / ε) = 0 := hθ0 _ hs.le
  have h2 : deriv θ (t / ε) = 0 := deriv_eq_zero_of_abs_lt hθ0 hs
  refine ⟨by simp [shrink, h1], ?_⟩
  rw [(hasDerivAt_shrink (hθ.differentiable (by simp)) ε t).deriv, h1, h2]
  simp

/-- The derivative of the shrunk identity is `1` where `|t| > 2 ε`. -/
theorem deriv_shrink_eq_one {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθ1 : ∀ s, 2 ≤ |s| → θ s = 1) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε < |t|) :
    deriv (shrink θ ε) t = 1 := by
  have hs : 2 < |t / ε| := by
    rw [abs_div, abs_of_pos hε, lt_div_iff₀ hε]
    exact ht
  have h1 : θ (t / ε) = 1 := hθ1 _ hs.le
  have h2 : deriv θ (t / ε) = 0 := deriv_eq_zero_of_two_lt_abs hθ1 hs
  rw [(hasDerivAt_shrink (hθ.differentiable (by simp)) ε t).deriv, h1, h2]
  simp

/-- The derivative of the shrunk identity is bounded independently of `ε`. -/
theorem exists_abs_deriv_shrink_le {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθ1 : ∀ s, 2 ≤ |s| → θ s = 1) (hθ01 : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t, |deriv (shrink θ ε) t| ≤ C := by
  have h1 : ContDiff ℝ 1 θ := hθ.of_le (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (h1.continuous_deriv le_rfl).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨1 + 2 * B, fun ε hε t => ?_⟩
  rw [(hasDerivAt_shrink (hθ.differentiable (by simp)) ε t).deriv]
  by_cases hs : |t / ε| ≤ 2
  · have hmem : t / ε ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hs
    have hb : |deriv θ (t / ε)| ≤ B := by simpa using hB _ hmem
    have hθb : |θ (t / ε)| ≤ 1 := by
      rw [abs_of_nonneg (hθ01 _).1]
      exact (hθ01 _).2
    calc |θ (t / ε) + t / ε * deriv θ (t / ε)|
        ≤ |θ (t / ε)| + |t / ε| * |deriv θ (t / ε)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 2 * B := by
          have := mul_le_mul hs hb (abs_nonneg _) (by norm_num)
          linarith
  · have hs' : 2 < |t / ε| := not_le.mp hs
    rw [hθ1 _ hs'.le, deriv_eq_zero_of_two_lt_abs hθ1 hs']
    simp only [mul_zero, add_zero, abs_one]
    linarith

/-- The shrunk identity is within `2 ε` of the identity. -/
theorem abs_shrink_sub_le {θ : ℝ → ℝ} (hθ : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1)
    (hθ1 : ∀ s, 2 ≤ |s| → θ s = 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |shrink θ ε t - t| ≤ 2 * ε := by
  by_cases hs : 2 ≤ |t / ε|
  · have h1 : θ (t / ε) = 1 := hθ1 _ hs
    simp only [shrink, h1, mul_one, sub_self, abs_zero]
    linarith
  · have hs' : |t / ε| < 2 := not_le.mp hs
    have ht : |t| < 2 * ε := by
      rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at hs'
      exact hs'
    have hb : |θ (t / ε) - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hθ (t / ε)).1, (hθ (t / ε)).2]
    calc |shrink θ ε t - t| = |t| * |θ (t / ε) - 1| := by
          rw [← abs_mul]; congr 1; simp only [shrink]; ring
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ 2 * ε := by linarith

/-- `|shrink θ ε t| ≤ C |t|` for a constant bounding the derivatives. -/
theorem abs_shrink_le {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) {ε : ℝ} {C : ℝ}
    (hC : ∀ t, |deriv (shrink θ ε) t| ≤ C) (t : ℝ) : |shrink θ ε t| ≤ C * |t| := by
  have hd : Differentiable ℝ (shrink θ ε) := (contDiff_shrink hθ ε).differentiable (by simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hlip : LipschitzWith (Real.toNNReal C) (shrink θ ε) :=
    lipschitzWith_of_nnnorm_deriv_le hd (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0, Real.norm_eq_abs]; exact hC x)
  have := hlip.dist_le_mul t 0
  simp only [shrink_zero, Real.dist_eq, sub_zero, Real.coe_toNNReal _ hC0] at this
  exact this

end LatticeProb.Elliptic.WeakDirichlet
