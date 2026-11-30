import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Local to global Hölder bounds

A finite cover of a compact closure provides a uniform scale at which nearby points lie in
one patch. This allows local Hölder bounds to be combined with pointwise bounds for distant pairs.
-/

namespace LatticeProb.Elliptic

open Set Metric LatticeProb.Euclidean.Lattice
open scoped ENNReal BigOperators

noncomputable section

/-- A compact set covered by centered balls has a finite subcover with a uniform scale for pairs. -/
theorem exists_finite_ball_cover_with_scale {α : Type*} [MetricSpace α] {K : Set α}
    (hK : IsCompact K) (r : α → ℝ) (hr : ∀ p ∈ K, 0 < r p) :
    ∃ t : Finset α, (∀ p ∈ t, p ∈ K) ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ K, ∃ p ∈ t, x ∈ ball p (r p)) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
        ∃ p ∈ t, x ∈ ball p (r p) ∧ y ∈ ball p (r p) := by
  classical
  let V : K → Set α := fun p => ball p.1 (r p.1)
  have hcover : K ⊆ ⋃ p : K, V p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  let t : Finset α := s.image Subtype.val
  have ht : ∀ p ∈ t, p ∈ K := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  have hcover' : K ⊆ ⋃ p : t, ball p.1 (r p.1) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, hxp⟩
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric hK
    (fun _ : t => isOpen_ball) hcover'
  refine ⟨t, ht, δ, hδ, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover' hx)
    exact ⟨p.1, p.2, hp⟩
  · intro x hx y _ hxy
    obtain ⟨p, hp⟩ := hδcover x hx
    exact ⟨p.1, p.2, hp (mem_ball_self hδ), hp (mem_ball.mpr (by simpa [dist_comm] using hxy))⟩

/-- Patch bounds with a common scale for nearby pairs control the full Hölder norm. -/
theorem c2HolderNorm_le_of_uniform_patches {d : ℕ} {ι : Type*} {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) {U : Set (Fin d → ℝ)} (S : ι → Set (Fin d → ℝ))
    (hcover : ∀ x ∈ U, ∃ p, x ∈ S p)
    (hclose : ∀ x ∈ U, ∀ y ∈ U, dist x y < δ → ∃ p, x ∈ S p ∧ y ∈ S p)
    (u : (Fin d → ℝ) → ℝ) (B : ℝ≥0∞)
    (hB : ∀ p, c2HolderNorm σ (S p) u ≤ B) :
    let K : ℝ := 1 + 2 / δ ^ σ
    c2HolderNorm σ U u ≤ ENNReal.ofReal
      (K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
        ∑ _ : Fin d, ∑ _ : Fin d, K) * B := by
  have hδσ : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  let K : ℝ := 1 + 2 / δ ^ σ
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have : 0 ≤ 2 / δ ^ σ := by positivity
    linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hs1 : 0 ≤ ∑ _ : Fin d, K := Finset.sum_nonneg fun _ _ => hK0
  have hs2 : 0 ≤ ∑ _ : Fin d, ∑ _ : Fin d, K := Finset.sum_nonneg fun _ _ => hs1
  change c2HolderNorm σ U u ≤ ENNReal.ofReal
    (K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
      ∑ _ : Fin d, ∑ _ : Fin d, K) * B
  rcases eq_or_lt_of_le (le_top : B ≤ ⊤) with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  let N := B.toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNK : N ≤ K * N := le_mul_of_one_le_left hN hK1
  have hlocal : ∀ p : ι, c2HolderNorm σ (S p) u < ⊤ :=
    fun p => (hB p).trans_lt hfin
  have hlocalN : ∀ p : ι, (c2HolderNorm σ (S p) u).toReal ≤ N :=
    fun p => ENNReal.toReal_mono hfin.ne (hB p)
  have h0 : ∀ x ∈ U, |u x| ≤ K * N := by
    intro x hx
    obtain ⟨p, hxp⟩ := hcover x hx
    exact ((abs_le_c2HolderNorm_toReal (hlocal p) hxp).trans (hlocalN p)).trans hNK
  have h1 : ∀ i x, x ∈ U → |partialDeriv i u x| ≤ K * N := by
    intro i x hx
    obtain ⟨p, hxp⟩ := hcover x hx
    exact ((abs_partialDeriv_le_c2HolderNorm_toReal (hlocal p) i hxp).trans
      (hlocalN p)).trans hNK
  have h2' : ∀ i j x, x ∈ U → |secondPartial i j u x| ≤ N := by
    intro i j x hx
    obtain ⟨p, hxp⟩ := hcover x hx
    exact (abs_secondPartial_le_c2HolderNorm_toReal (hlocal p) i j hxp).trans
      (hlocalN p)
  have h2 : ∀ i j x, x ∈ U → |secondPartial i j u x| ≤ K * N :=
    fun i j x hx => (h2' i j x hx).trans hNK
  have hH : ∀ i j x, x ∈ U → ∀ y ∈ U,
      |secondPartial i j u x - secondPartial i j u y| ≤ K * N * radius (x - y) ^ σ := by
    intro i j x hx y hy
    by_cases hxy : dist x y < δ
    · obtain ⟨p, hxp, hyp⟩ := hclose x hx y hy hxy
      calc |secondPartial i j u x - secondPartial i j u y|
          ≤ (c2HolderNorm σ (S p) u).toReal * radius (x - y) ^ σ :=
            abs_sub_secondPartial_le_c2HolderNorm_toReal (hlocal p) i j hxp hyp
        _ ≤ K * N * radius (x - y) ^ σ :=
          mul_le_mul_of_nonneg_right ((hlocalN p).trans hNK)
            (Real.rpow_nonneg (radius_nonneg _) _)
    · have hdist : δ ≤ radius (x - y) := by
        exact (not_lt.mp hxy).trans (by rw [dist_eq_norm]; exact pi_norm_le_radius _)
      have hpow : δ ^ σ ≤ radius (x - y) ^ σ := Real.rpow_le_rpow hδ.le hdist hσ.le
      have hKN : 2 * N ≤ K * N * δ ^ σ := by
        dsimp [K]
        field_simp
        nlinarith
      calc |secondPartial i j u x - secondPartial i j u y|
          ≤ |secondPartial i j u x| + |secondPartial i j u y| := abs_sub _ _
        _ ≤ 2 * N := by linarith [h2' i j x hx, h2' i j y hy]
        _ ≤ K * N * δ ^ σ := hKN
        _ ≤ K * N * radius (x - y) ^ σ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK0 hN)
  refine (c2HolderNorm_le_of_bounds h0 h1 h2 hH).trans (le_of_eq ?_)
  change _ = ENNReal.ofReal (K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
    ∑ _ : Fin d, ∑ _ : Fin d, K) * B
  rw [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_add (by positivity) hs2,
    ENNReal.ofReal_add (by positivity) hs2, ENNReal.ofReal_add hK0 hs1]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hs1),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hK0), ENNReal.ofReal_mul hK0, add_mul,
    Finset.sum_mul]
  rfl

/-- Local Hölder bounds on a finite ball cover control the global norm. -/
theorem exists_c2HolderNorm_le_of_local_cover {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsCompact (closure U)) (r : (Fin d → ℝ) → ℝ)
    (hr : ∀ p ∈ closure U, 0 < r p) :
    ∃ t : Finset (Fin d → ℝ), (∀ p ∈ t, p ∈ closure U) ∧
      ∀ (σ : ℝ), 0 < σ → σ < 1 → ∃ C : ℝ, 0 < C ∧
        ∀ (u : (Fin d → ℝ) → ℝ) (B : ℝ≥0∞),
          (∀ p ∈ t, c2HolderNorm σ (U ∩ ball p (r p)) u ≤ B) →
          c2HolderNorm σ U u ≤ ENNReal.ofReal C * B := by
  classical
  obtain ⟨t, ht, δ, hδ, hcover, hclose⟩ :=
    exists_finite_ball_cover_with_scale hU r hr
  refine ⟨t, ht, fun σ hσ _ => ?_⟩
  let K : ℝ := 1 + 2 / δ ^ σ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
    ∑ _ : Fin d, ∑ _ : Fin d, K, by positivity, ?_⟩
  intro u B hB
  exact c2HolderNorm_le_of_uniform_patches hσ hδ (fun p : t => U ∩ ball p (r p))
    (fun x hx => by
      obtain ⟨p, hp, hxp⟩ := hcover x (subset_closure hx)
      exact ⟨⟨p, hp⟩, hx, hxp⟩)
    (fun x hx y hy hxy => by
      obtain ⟨p, hp, hxp, hyp⟩ := hclose x (subset_closure hx) y (subset_closure hy) hxy
      exact ⟨⟨p, hp⟩, ⟨hx, hxp⟩, ⟨hy, hyp⟩⟩)
    u B (fun p => hB p p.property)

/-- Centered estimates at any common radius control the norm on a smaller set,
with an inverse-radius bound for the patching constant. -/
theorem c2HolderNorm_le_of_centered_ball_bounds {d : ℕ} {σ r : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    {S U : Set (Fin d → ℝ)} (hSU : S ⊆ U) (u : (Fin d → ℝ) → ℝ) (B : ℝ≥0∞)
    (hB : ∀ x ∈ S, c2HolderNorm σ (U ∩ ball x r) u ≤ B) :
    c2HolderNorm σ S u ≤ ENNReal.ofReal (3 * (1 + d + 2 * (d : ℝ) ^ 2) / r) * B := by
  have h := c2HolderNorm_le_of_uniform_patches hσ hr (fun x : S => U ∩ ball (x : Fin d → ℝ) r)
    (fun x hx => ⟨⟨x, hx⟩, hSU hx, mem_ball_self hr⟩)
    (fun x hx y hy hxy => ⟨⟨x, hx⟩, ⟨hSU hx, mem_ball_self hr⟩,
      ⟨hSU hy, mem_ball.mpr (by simpa only [dist_comm] using hxy)⟩⟩)
    u B (fun x => hB x x.property)
  let K := (1 : ℝ) + 2 / r ^ σ
  change c2HolderNorm σ S u ≤ ENNReal.ofReal
    (K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
      ∑ _ : Fin d, ∑ _ : Fin d, K) * B at h
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hKr : K ≤ 3 / r := by
    have hrσ : r ≤ r ^ σ := Real.self_le_rpow_of_le_one hr.le hr₁ hσ'.le
    have h₀ : 1 ≤ 1 / r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hr₁)
    have h₁ : 2 / r ^ σ ≤ 2 / r := div_le_div_of_nonneg_left (by norm_num)
      hr hrσ
    dsimp [K]
    calc
      _ ≤ 1 / r + 2 / r := add_le_add h₀ h₁
      _ = _ := by ring
  have he : K + ∑ _ : Fin d, K + ∑ _ : Fin d, ∑ _ : Fin d, K +
      ∑ _ : Fin d, ∑ _ : Fin d, K = (1 + d + 2 * (d : ℝ) ^ 2) * K := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hKr (by positivity)).trans_eq (by ring)

end
end LatticeProb.Elliptic
