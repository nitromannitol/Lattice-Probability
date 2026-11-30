import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.Elliptic.HolderInteriorCutoff

/-!
# Hölder norms of functions supported in a smaller patch

When the support is separated from the edge of a relative patch, the
Hölder norm on the patch controls the norm on the full domain.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private theorem supNorm_le_of_zero_outside {U S : Set (E (d := d))} {g : E (d := d) → ℝ}
    (hg : ∀ x ∈ U, x ∉ S → g x = 0) : supNorm U g ≤ supNorm S g := by
  refine iSup_le fun x => iSup_le fun hx => ?_
  by_cases hxS : x ∈ S
  · exact le_iSup_of_le x (le_iSup_of_le hxS le_rfl)
  · simp only [hg x hx hxS, abs_zero, ENNReal.ofReal_zero, zero_le]

/-- A scalar Hölder bound extends across a support-free gap. -/
theorem c0HolderNorm_le_of_support_gap {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {U S : Set (E (d := d))} {g : E (d := d) → ℝ}
    (hzero : ∀ x ∈ U, x ∉ S → g x = 0)
    (hgap : ∀ x ∈ U, x ∉ S → ∀ y ∈ U, g y ≠ 0 → τ ≤ radius (x - y))
    (hfin : c0HolderNorm σ S g < ⊤) :
    c0HolderNorm σ U g ≤ ENNReal.ofReal (2 * max 1 ((τ ^ σ)⁻¹)) * c0HolderNorm σ S g := by
  let N := (c0HolderNorm σ S g).toReal
  let Q := max 1 ((τ ^ σ)⁻¹)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hτp : 0 < τ ^ σ := Real.rpow_pos_of_pos hτ _
  have hs (y : E (d := d)) (hy : y ∈ S) : |g y| ≤ N :=
    (abs_le_supNorm_toReal_of_c0HolderNorm_lt_top hfin hy).trans
      (ENNReal.toReal_mono hfin.ne le_self_add)
  have hcross (x : E (d := d)) (hx : x ∈ U) (hxS : x ∉ S)
      (y : E (d := d)) (hy : y ∈ U) (hyS : y ∈ S) :
      |g x - g y| ≤ Q * N * radius (x - y) ^ σ := by
    rw [hzero x hx hxS, zero_sub, abs_neg]
    by_cases hg : g y = 0
    · rw [hg, abs_zero]
      exact mul_nonneg (mul_nonneg hQ₀ hN) (Real.rpow_nonneg (radius_nonneg _) _)
    · have hd : τ ^ σ ≤ radius (x - y) ^ σ := Real.rpow_le_rpow hτ.le (hgap x hx hxS y hy hg) hσ
      have h₁ : 1 ≤ Q * radius (x - y) ^ σ := by
        calc
          1 = (τ ^ σ)⁻¹ * τ ^ σ := (inv_mul_cancel₀ hτp.ne').symm
          _ ≤ Q * radius (x - y) ^ σ := mul_le_mul (le_max_right _ _) hd hτp.le hQ₀
      calc
        _ ≤ N := hs y hyS
        _ = N * 1 := (mul_one _).symm
        _ ≤ N * (Q * radius (x - y) ^ σ) := mul_le_mul_of_nonneg_left h₁ hN
        _ = _ := by ring
  have hH : holderSeminorm σ U g ≤ ENNReal.ofReal (Q * N) := by
    apply holderSeminorm_le_of_increment_bound
    intro x hx y hy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · have h := abs_sub_le_holderSeminorm_toReal hfin hxS hyS
      have h' : (holderSeminorm σ S g).toReal ≤ N :=
        ENNReal.toReal_mono hfin.ne le_add_self
      exact h.trans (mul_le_mul_of_nonneg_right
        (h'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hN))
        (Real.rpow_nonneg (radius_nonneg _) _))
    · rw [abs_sub_comm, HolderExtension.InteriorCutoff.radius_sub_comm]
      exact hcross y hy hyS x hx hxS
    · exact hcross x hx hxS y hy hyS
    · rw [hzero x hx hxS, hzero y hy hyS, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hQ₀ hN) (Real.rpow_nonneg (radius_nonneg _) _)
  have hU : supNorm U g ≤ ENNReal.ofReal (Q * N) := by
    refine (supNorm_le_of_zero_outside hzero).trans
      ((show supNorm S g ≤ c0HolderNorm σ S g from le_self_add).trans ?_)
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hN)
  calc
    c0HolderNorm σ U g ≤ ENNReal.ofReal (Q * N) + ENNReal.ofReal (Q * N) := add_le_add hU hH
    _ = ENNReal.ofReal (2 * Q) * c0HolderNorm σ S g := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_toReal hfin.ne,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Q)]
      congr 1
      ring

/-- The same support gap controls the second-order Hölder norm. -/
theorem c2HolderNorm_le_of_support_gap {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {U S : Set (E (d := d))} {u : E (d := d) → ℝ}
    (hgap : ∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∈ tsupport u → τ ≤ radius (x - y))
    (hfin : c2HolderNorm σ S u < ⊤) :
    c2HolderNorm σ U u ≤ ENNReal.ofReal (2 * max 1 ((τ ^ σ)⁻¹)) * c2HolderNorm σ S u := by
  let Q := ENNReal.ofReal (2 * max 1 ((τ ^ σ)⁻¹))
  have hQ : 1 ≤ Q := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    linarith [le_max_left (1 : ℝ) ((τ ^ σ)⁻¹)]
  have hnot (x : E (d := d)) (hx : x ∈ U) (hxS : x ∉ S) : x ∉ tsupport u := by
    intro hs
    have h := hgap x hx hxS x hx hs
    simp [radius_norm] at h
    linarith
  have h0 : supNorm U u ≤ Q * supNorm S u :=
    (supNorm_le_of_zero_outside fun x hx hxS => image_eq_zero_of_notMem_tsupport (hnot x hx hxS)).trans
      (by simpa only [one_mul] using mul_le_mul' hQ (le_refl (supNorm S u)))
  have h1 (i : Fin d) : supNorm U (partialDeriv i u) ≤ Q * supNorm S (partialDeriv i u) :=
    (supNorm_le_of_zero_outside fun x hx hxS => HolderExtension.InteriorCutoff.partialDeriv_eq_zero_of_notMem i
      (hnot x hx hxS)).trans
      (by simpa only [one_mul] using mul_le_mul' hQ (le_refl (supNorm S (partialDeriv i u))))
  have h2 (i j : Fin d) : c0HolderNorm σ U (secondPartial i j u) ≤ Q * c0HolderNorm σ S (secondPartial i j u) := by
    have hs (y : E (d := d)) (hy : secondPartial i j u y ≠ 0) : y ∈ tsupport u := by
      apply tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := u) 2
      apply subset_tsupport
      intro h
      apply hy
      simp only [secondPartial, h, zero_apply]
    exact c0HolderNorm_le_of_support_gap hσ hτ
      (fun x hx hxS => not_not.mp (fun h => hnot x hx hxS (hs x h)))
      (fun x hx hxS y hy hy' => hgap x hx hxS y hy (hs y hy'))
      (ENNReal.add_lt_top.mpr ⟨(secondPartial_supNorm_le_c2HolderNorm i j).trans_lt hfin,
        (secondPartial_holderSeminorm_le_c2HolderNorm i j).trans_lt hfin⟩)
  have hsplit (T : Set (E (d := d))) : c2HolderNorm σ T u =
      supNorm T u + (∑ i, supNorm T (partialDeriv i u)) +
        ∑ i, ∑ j, c0HolderNorm σ T (secondPartial i j u) := by
    simp only [c2HolderNorm, c0HolderNorm, Finset.sum_add_distrib]
    ac_rfl
  rw [hsplit U, hsplit S, mul_add, mul_add]
  simp_rw [Finset.mul_sum]
  exact add_le_add (add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j)

end LatticeProb.Elliptic
