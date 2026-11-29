import LatticeProb.Analysis.Elliptic.FlattenedLaplacian

/-!
# Ellipticity in flattened graph coordinates

Quantitative lower ellipticity bounds for a graph shear with bounded coordinate gradient.
-/

open scoped BigOperators

namespace LatticeProb.Elliptic

/-- Independence of one coordinate makes its partial derivative vanish. -/
theorem partialDeriv_eq_zero_of_update_eq {d : ℕ} (i : Fin d)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x)
    (hind : ∀ t, g (Function.update x i t) = g x) : partialDeriv i g x = 0 := by
  have hg' : DifferentiableAt ℝ g (Function.update x i (x i)) := by simpa using hg
  have hd := hg'.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  have he : deriv (g ∘ Function.update x i) (x i) = partialDeriv i g x := by
    simpa [partialDeriv, Function.comp_def] using hd.deriv
  have hc : g ∘ Function.update x i = fun _ => g x := funext hind
  rw [hc] at he
  simpa using he.symm

private theorem graphDerivative_sum_self {d : ℕ} (i : Fin d) (ε : ℝ)
    (g : (Fin d → ℝ) → ℝ) (x q : Fin d → ℝ) (hi : partialDeriv i g x = 0) :
    (∑ j, graphDerivative i ε g x j i * q j) = ε * q i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [graphDerivative, hi]
  · intro j _ hji
    simp [graphDerivative, hji]
  · intro hi'
    exact (hi' (Finset.mem_univ i)).elim

private theorem graphDerivative_sum_ne {d : ℕ} (i l : Fin d) (ε : ℝ)
    (g : (Fin d → ℝ) → ℝ) (x q : Fin d → ℝ) (hli : l ≠ i) :
    (∑ j, graphDerivative i ε g x j l * q j) =
      q l - ε * partialDeriv l g x * q i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ
    (fun j => graphDerivative i ε g x j l * q j) (Finset.mem_univ i)]
  have hs : (∑ j ∈ Finset.univ.erase i, graphDerivative i ε g x j l * q j) = q l := by
    rw [Finset.sum_eq_single l]
    · simp [graphDerivative, hli]
    · intro j hj hjl
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [graphDerivative, hji, hjl]
    · intro hl
      exact (hl (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)).elim
  rw [hs]
  simp [graphDerivative, hli]
  ring

/-- The transpose of the graph derivative controls the Euclidean square sum. -/
theorem sum_sq_le_of_graphDerivative {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ)
    (hε : ε ^ 2 = 1) (hi : partialDeriv i g x = 0) (q : Fin d → ℝ) :
    ∑ j, (q j) ^ 2 ≤
      (2 + 2 * ∑ j, (partialDeriv j g x) ^ 2) *
        ∑ l, (∑ j, graphDerivative i ε g x j l * q j) ^ 2 := by
  classical
  let z : Fin d → ℝ := fun l => ∑ j, graphDerivative i ε g x j l * q j
  have hzi : z i = ε * q i := graphDerivative_sum_self i ε g x q hi
  have hzi_sq : (z i) ^ 2 = (q i) ^ 2 := by
    rw [hzi, mul_pow, hε, one_mul]
  have hzbound : (z i) ^ 2 ≤ ∑ l, (z l) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have hpoint (l : Fin d) : q l ^ 2 ≤
      2 * (z l) ^ 2 + 2 * (partialDeriv l g x) ^ 2 * (z i) ^ 2 := by
    by_cases hli : l = i
    · subst l
      rw [hi]
      nlinarith [sq_nonneg (z i)]
    · have hz : z l = q l - partialDeriv l g x * z i := by
        rw [show z l = _ from graphDerivative_sum_ne i l ε g x q hli, hzi]
        ring
      calc
        q l ^ 2 = (z l + partialDeriv l g x * z i) ^ 2 := by rw [hz]; ring
        _ ≤ _ := by nlinarith [sq_nonneg (z l - partialDeriv l g x * z i)]
  calc
    ∑ j, q j ^ 2 ≤ ∑ l, (2 * (z l) ^ 2 +
        2 * (partialDeriv l g x) ^ 2 * (z i) ^ 2) := Finset.sum_le_sum fun l _ => hpoint l
    _ = (2 + 2 * ∑ j, (partialDeriv j g x) ^ 2) * (z i) ^ 2 +
        2 * ((∑ l, (z l) ^ 2) - (z i) ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ (2 + 2 * ∑ j, (partialDeriv j g x) ^ 2) * ∑ l, (z l) ^ 2 := by
      have hs : 0 ≤ ∑ j, (partialDeriv j g x) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hzbound)]

/-- The quadratic form of the transformed identity matrix is a sum of squares. -/
theorem graphDerivative_quadratic_form {d : ℕ} (i : Fin d) (ε : ℝ)
    (g : (Fin d → ℝ) → ℝ) (x q : Fin d → ℝ) :
    (∑ j, ∑ k, (∑ l, graphDerivative i ε g x j l * graphDerivative i ε g x k l) *
      q j * q k) =
    ∑ l, (∑ j, graphDerivative i ε g x j l * q j) ^ 2 := by
  classical
  simp_rw [Finset.sum_mul, pow_two, Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  trans ∑ k, ∑ l, ∑ j, graphDerivative i ε g x j l *
      graphDerivative i ε g x k l * q j * q k
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- A coordinate-gradient bound gives a uniform positive lower ellipticity constant. -/
theorem graphDerivative_uniform_ellipticity {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ) (Λ G a₀ : ℝ)
    (hΛ : 0 < Λ) (hG : 0 ≤ G) (ha : Λ⁻¹ ≤ a₀) (hε : ε ^ 2 = 1)
    (hi : partialDeriv i g x = 0) (hgrad : ∀ j, |partialDeriv j g x| ≤ G)
    (q : Fin d → ℝ) :
    (Λ * (2 + 2 * (d : ℝ) * G ^ 2))⁻¹ * (∑ j, q j ^ 2) ≤
      ∑ j, ∑ k, (a₀ * (∑ l, graphDerivative i ε g x j l *
        graphDerivative i ε g x k l)) * q j * q k := by
  classical
  let C : ℝ := 2 + 2 * (d : ℝ) * G ^ 2
  let Z : ℝ := ∑ l, (∑ j, graphDerivative i ε g x j l * q j) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgrad' : (∑ j, (partialDeriv j g x) ^ 2) ≤ (d : ℝ) * G ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin d, G ^ 2 := Finset.sum_le_sum fun j _ => by
        have h := (sq_le_sq₀ (abs_nonneg (partialDeriv j g x)) hG).2 (hgrad j)
        simpa only [sq_abs] using h
      _ = _ := by simp
  have hq : (∑ j, q j ^ 2) ≤ C * Z := by
    calc
      _ ≤ (2 + 2 * ∑ j, (partialDeriv j g x) ^ 2) * Z :=
        sum_sq_le_of_graphDerivative i ε x hε hi q
      _ ≤ C * Z := by
        apply mul_le_mul_of_nonneg_right _ hZ
        dsimp [C]
        linarith
  have hquot : (∑ j, q j ^ 2) / C ≤ Z := (div_le_iff₀ hC).2 (by simpa [mul_comm] using hq)
  have hm := mul_le_mul_of_nonneg_left hquot (le_of_lt (inv_pos.mpr hΛ))
  have ha' := mul_le_mul_of_nonneg_right ha hZ
  have hform : (∑ j, ∑ k, (a₀ * (∑ l, graphDerivative i ε g x j l *
      graphDerivative i ε g x k l)) * q j * q k) = a₀ * Z := by
    dsimp [Z]
    rw [← graphDerivative_quadratic_form i ε g x q]
    calc
      _ = ∑ j, ∑ k, a₀ * ((∑ l, graphDerivative i ε g x j l *
          graphDerivative i ε g x k l) * q j * q k) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp only [Finset.mul_sum]
  rw [hform]
  dsimp [C] at hm ⊢
  calc
    _ = Λ⁻¹ * ((∑ j, q j ^ 2) / (2 + 2 * (d : ℝ) * G ^ 2)) := by
      rw [mul_inv_rev]
      ring
    _ ≤ Λ⁻¹ * Z := hm
    _ ≤ a₀ * Z := ha'

end LatticeProb.Elliptic
