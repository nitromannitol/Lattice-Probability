import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderLowerOrderProducts

/-!
# Absorption of coefficient errors on a half-space

A constant-coefficient estimate absorbs both the frozen leading-coefficient error and the
bounded first- and zeroth-order terms. The equation is required only on the half-space.
-/

namespace LatticeProb.Elliptic.HolderExtension

open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- A constant-coefficient estimate absorbs small leading errors and bounded lower-order terms. -/
theorem exists_c2HolderNorm_le_of_coefficient_errors
    {S : Set (E d)} {σ K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hinterp : ∀ ε > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ →
      c0HolderNorm σ S u ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u ∧
      ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u F g : E d → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ →
      ∀ (a : Fin d → Fin d → E d → ℝ) (b : Fin d → E d → ℝ) (c : E d → ℝ),
      (∀ i j, c0HolderNorm σ S (a i j) ≤ ENNReal.ofReal (1 / (4 * K))) →
      (∀ i, c0HolderNorm σ S (b i) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ S c ≤ ENNReal.ofReal B →
      c2HolderNorm σ S u ≤ ENNReal.ofReal K *
        (supNorm S u + c0HolderNorm σ S F) →
      Set.EqOn F
        (g + (∑ i, ∑ j, a i j * secondPartial i j u) +
          ((∑ i, b i * partialDeriv i u) + c * u)) S →
      c2HolderNorm σ S u ≤ ENNReal.ofReal C *
        (supNorm S u + c0HolderNorm σ S g) := by
  classical
  let α : ℝ := 1 / (4 * K)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨C₀, hC₀, hlower⟩ :=
    exists_c0HolderNorm_linear_lower_order_le hα hB hinterp
  have hquarter : K * α = 1 / 4 := by dsimp [α]; field_simp
  have hquarterENN : ENNReal.ofReal K * ENNReal.ofReal α = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_mul hK.le, hquarter]
  have hhalf : ENNReal.ofReal K * ENNReal.ofReal α + ENNReal.ofReal K * ENNReal.ofReal α =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hquarterENN, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  refine ⟨2 * K * (1 + C₀), by positivity, ?_⟩
  intro u F g hu hn a b c ha hb hc hmodel hF
  let U := supNorm S u
  let N := c2HolderNorm σ S u
  let G := c0HolderNorm σ S g
  let P := ENNReal.ofReal α
  let Q := ENNReal.ofReal C₀
  have hlead : c0HolderNorm σ S (∑ i, ∑ j, a i j * secondPartial i j u) ≤
      P * N := c0HolderNorm_sum_mul_secondPartial_le a u ha
  have hlower' : c0HolderNorm σ S ((∑ i, b i * partialDeriv i u) + c * u) ≤
      Q * U + P * N := hlower b c hu hn hb hc
  have hFbound : c0HolderNorm σ S F ≤ (G + P * N) + (Q * U + P * N) := by
    rw [c0HolderNorm_congr hF]
    exact (c0HolderNorm_add_le _ _).trans
      (add_le_add ((c0HolderNorm_add_le _ _).trans (add_le_add le_rfl hlead)) hlower')
  have hbound : N ≤ ENNReal.ofReal K * (U + ((G + P * N) + (Q * U + P * N))) :=
    hmodel.trans (mul_le_mul' le_rfl (add_le_add le_rfl hFbound))
  have habound : N ≤ ENNReal.ofReal K * (U + G + Q * U) + ENNReal.ofReal (1 / 2 : ℝ) * N := by
    calc N ≤ ENNReal.ofReal K * (U + ((G + P * N) + (Q * U + P * N))) := hbound
      _ = ENNReal.ofReal K * (U + G + Q * U) +
          (ENNReal.ofReal K * P + ENNReal.ofReal K * P) * N := by ring
      _ = ENNReal.ofReal K * (U + G + Q * U) + ENNReal.ofReal (1 / 2 : ℝ) * N := by
        rw [show ENNReal.ofReal K * P + ENNReal.ofReal K * P =
          ENNReal.ofReal (1 / 2 : ℝ) from hhalf]
  have hab := le_of_le_add_ofReal_mul_self hn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) habound
  have htwo : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [htwo] at hab
  have hmajor : U + G + Q * U ≤ (1 + Q) * (U + G) := by
    calc U + G + Q * U ≤ U + G + Q * U + Q * G := le_self_add
      _ = (1 + Q) * (U + G) := by ring
  have hCeq : ENNReal.ofReal (2 * K * (1 + C₀)) =
      ENNReal.ofReal 2 * ENNReal.ofReal K * (1 + Q) := by
    dsimp [Q]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) hC₀, ENNReal.ofReal_one]
  calc N ≤ ENNReal.ofReal 2 * (ENNReal.ofReal K * (U + G + Q * U)) := hab
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal K * ((1 + Q) * (U + G))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hmajor)
    _ = ENNReal.ofReal (2 * K * (1 + C₀)) * (U + G) := by rw [hCeq]; ring

/-- The coefficient absorption estimate on a coordinate half-space. -/
theorem exists_c2HolderNorm_halfSpace_le_of_coefficient_errors
    (n : Fin d) {σ K B : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hK : 0 < K) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u F g : E d → ℝ},
      ContDiffOn ℝ 2 u (halfSpace n) → c2HolderNorm σ (halfSpace n) u < ⊤ →
      ∀ (a : Fin d → Fin d → E d → ℝ) (b : Fin d → E d → ℝ) (c : E d → ℝ),
      (∀ i j, c0HolderNorm σ (halfSpace n) (a i j) ≤ ENNReal.ofReal (1 / (4 * K))) →
      (∀ i, c0HolderNorm σ (halfSpace n) (b i) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ (halfSpace n) c ≤ ENNReal.ofReal B →
      c2HolderNorm σ (halfSpace n) u ≤ ENNReal.ofReal K *
        (supNorm (halfSpace n) u + c0HolderNorm σ (halfSpace n) F) →
      Set.EqOn F
        (g + (∑ i, ∑ j, a i j * secondPartial i j u) +
          ((∑ i, b i * partialDeriv i u) + c * u)) (halfSpace n) →
      c2HolderNorm σ (halfSpace n) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace n) u + c0HolderNorm σ (halfSpace n) g) := by
  exact exists_c2HolderNorm_le_of_coefficient_errors hK hB fun _ hε =>
    exists_c0HolderNorm_lower_order_le_of_halfSpace n hσ hσ' hε

end
end LatticeProb.Elliptic.HolderExtension
