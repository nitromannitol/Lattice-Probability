import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314Statement
import LatticeProb.Prob.CellConfigurations.DyadicCellMass

/-!
# Gwynne–Miller–Sheffield, Lemma 3.14: good starting points are dense at the scale of `S_k`

In the proof of Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515, p. 45) the
starting points `z_1^m, …, z_N^m` are chosen so that every point of the square `Ŝ_m` lies within
`δ |Ŝ_m|` of one of them (condition 2 of the proof). This module proves the deterministic covering
fact used in that step, in the form needed when the fraction of bad starting points of `S_k` tends
to `0`:

* `exists_mem_cornerSquare_dist_lt`: if the bad points of a square of side `ℓ` have area less than
  `(ηℓ/4)²`, every point of the square is at distance less than `ηℓ` from a good point of it;
* `eventually_forall_exists_good_near`: if the Lebesgue fraction of bad points of the square `S_k`
  around the origin tends to `0`, then for all large `k` every point of `S_k` is at distance less
  than `η |S_k|` from a good point of `S_k`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedGMS.GMS

open StatementIngredients LatticeProb.CellConfigCappedSquare LatticeProb.DyadicOffset

/-- **A good point near every point of a square.** If the set of the points `w` of the square
`[a, a + ℓ] × [b, b + ℓ]` at which `G w` fails has area less than `(ηℓ/4)²`, with `0 < η ≤ 1`,
then every point `z` of the square is at distance less than `ηℓ` from a point of the square at
which `G` holds. -/
theorem exists_mem_cornerSquare_dist_lt {a b ℓ η : ℝ} (hℓ : 0 < ℓ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (G : ℂ → Prop)
    (hbad : volume {w | w ∈ cornerSquare a b ℓ ∧ ¬ G w} <
      ENNReal.ofReal (η * ℓ / 4) * ENNReal.ofReal (η * ℓ / 4))
    {z : ℂ} (hz : z ∈ cornerSquare a b ℓ) :
    ∃ w ∈ cornerSquare a b ℓ, G w ∧ dist z w < η * ℓ := by
  set c : ℝ := η * ℓ / 4 with hc
  have hηℓ : η * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hη1
  have hηℓ0 : 0 < η * ℓ := mul_pos hη0 hℓ
  have hcℓ : c ≤ ℓ := by linarith
  rw [mem_cornerSquare] at hz
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
  set a' : ℝ := min z.re (a + ℓ - c) with ha'
  set b' : ℝ := min z.im (b + ℓ - c) with hb'
  have ha1 : a ≤ a' := le_min hz1 (by linarith)
  have ha2 : a' ≤ a + ℓ - c := min_le_right _ _
  have ha3 : z.re - c ≤ a' := le_min (by linarith) (by linarith)
  have ha4 : a' ≤ z.re := min_le_left _ _
  have hb1 : b ≤ b' := le_min hz3 (by linarith)
  have hb2 : b' ≤ b + ℓ - c := min_le_right _ _
  have hb3 : z.im - c ≤ b' := le_min (by linarith) (by linarith)
  have hb4 : b' ≤ z.im := min_le_left _ _
  have hsub : cornerSquare a' b' c ⊆ cornerSquare a b ℓ := by
    intro w hw
    rw [mem_cornerSquare] at hw ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hw
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hnear : ∀ w ∈ cornerSquare a' b' c, dist z w < η * ℓ := by
    intro w hw
    rw [mem_cornerSquare] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hre : |(z - w).re| ≤ c := by
      rw [Complex.sub_re, abs_le]
      constructor <;> linarith
    have him : |(z - w).im| ≤ c := by
      rw [Complex.sub_im, abs_le]
      constructor <;> linarith
    rw [dist_eq_norm]
    calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ c + c := add_le_add hre him
      _ < η * ℓ := by linarith
  by_contra hne
  have hsubbad : cornerSquare a' b' c ⊆ {w | w ∈ cornerSquare a b ℓ ∧ ¬ G w} := by
    intro w hw
    exact ⟨hsub hw, fun hG => hne ⟨w, hsub hw, hG, hnear w hw⟩⟩
  have hvol := measure_mono (μ := volume) hsubbad
  rw [volume_cornerSquare] at hvol
  exact (not_le.2 hbad) hvol

private theorem lt_mul_of_inv_mul_lt_aux {A B c : ℝ≥0∞} (h0 : A ≠ 0) (htop : A ≠ ⊤)
    (h : A⁻¹ * B < c) : B < A * c := by
  have hlt := ENNReal.mul_lt_mul_left h0 htop h
  rwa [mul_comm, ENNReal.mul_inv_cancel_left h0 htop, mul_comm] at hlt

/-- **Good starting points are dense at the scale of the squares around the origin.** If the
Lebesgue fraction of the points `z ∈ S_k` at which `G k z` fails tends to `0`, then for every
`0 < η ≤ 1`, for all large `k`, every point of `S_k` is at distance less than `η |S_k|` from a
point of `S_k` at which `G k` holds. -/
theorem eventually_forall_exists_good_near (q : DyadicCoord) {G : ℤ → ℂ → Prop}
    (h : Tendsto (fun k : ℤ => (volume (squareAt q.1 q.2.1 q.2.2 k 0))⁻¹ *
      volume {z | z ∈ squareAt q.1 q.2.1 q.2.2 k 0 ∧ ¬ G k z}) atTop (𝓝 0))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ k : ℤ in atTop, ∀ z ∈ squareAt q.1 q.2.1 q.2.2 k 0,
      ∃ w ∈ squareAt q.1 q.2.1 q.2.2 k 0, G k w ∧ dist z w < η * dyadicSide q k := by
  have hη4 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hc0 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) * ENNReal.ofReal (η / 4) :=
    ENNReal.mul_pos hη4.ne' hη4.ne'
  filter_upwards [h.eventually (gt_mem_nhds hc0)] with k hk z hz
  have hℓ : 0 < dyadicSide q k := by
    unfold dyadicSide
    positivity
  have hS : squareAt q.1 q.2.1 q.2.2 k 0 = cornerSquare (gridFloor q.1 q.2.1 k (0 : ℂ).re)
      (gridFloor q.1 q.2.2 k (0 : ℂ).im) (dyadicSide q k) := rfl
  rw [hS] at hk hz ⊢
  refine exists_mem_cornerSquare_dist_lt hℓ hη0 hη1 (G k) ?_ hz
  rw [volume_cornerSquare] at hk
  have hℓ' : (0 : ℝ≥0∞) < ENNReal.ofReal (dyadicSide q k) := ENNReal.ofReal_pos.2 hℓ
  have hA0 : ENNReal.ofReal (dyadicSide q k) * ENNReal.ofReal (dyadicSide q k) ≠ 0 :=
    (ENNReal.mul_pos hℓ'.ne' hℓ'.ne').ne'
  have hAtop : ENNReal.ofReal (dyadicSide q k) * ENNReal.ofReal (dyadicSide q k) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hlt := lt_mul_of_inv_mul_lt_aux hA0 hAtop hk
  have hsplit : ENNReal.ofReal (η * dyadicSide q k / 4) =
      ENNReal.ofReal (η / 4) * ENNReal.ofReal (dyadicSide q k) := by
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ η / 4 by positivity)]
    congr 1
    ring
  rw [hsplit]
  exact hlt.trans_eq (by ring)

end ReflectedGMS.GMS
