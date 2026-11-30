/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPrimeChain at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.Step

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF

theorem partC_prime_five_chain {ξ : ℝ} {f : ℂ → ℝ}
    (side : Fin 4) (p : Fin 5 → ℝ → ℂ) (d : Fin 4 → ℝ → ℂ)
    (hp : ∀ i, AdmPath (partCPrimeLongRect side i).toSet
      (partCPrimeLongRect side i).side₁
      (partCPrimeLongRect side i).side₂ (p i))
    (hd : ∀ i, AdmPath (partCPrimeJoinRect side i).toSet
      (partCPrimeJoinRect side i).side₁
      (partCPrimeJoinRect side i).side₂ (d i)) :
    ∃ r : ℝ → ℂ,
      AdmPath (partCPrimeWideRect side).toSet
        (partCPrimeWideRect side).side₁
        (partCPrimeWideRect side).side₂ r ∧
      lfppLen ξ f r ≤
        (((lfppLen ξ f (p 0) + lfppLen ξ f (d 0) + lfppLen ξ f (p 1)) +
          lfppLen ξ f (d 1) + lfppLen ξ f (p 2)) +
          lfppLen ξ f (d 2) + lfppLen ξ f (p 3)) +
          lfppLen ξ f (d 3) + lfppLen ξ f (p 4) := by
  have hzero : AdmPath (partCPrimePrefixRect side 0).toSet
      (partCPrimePrefixRect side 0).side₁
      (partCPrimePrefixRect side 0).side₂ (p 0) := by
    simpa [partC_prime_prefix_zero side] using hp 0
  obtain ⟨r₁, hr₁, h₁⟩ := partC_prime_step (ξ := ξ) (f := f)
    side 0 hzero (hp 1) (hd 0)
  obtain ⟨r₂, hr₂, h₂⟩ := partC_prime_step (ξ := ξ) (f := f)
    side 1 hr₁ (hp 2) (hd 1)
  obtain ⟨r₃, hr₃, h₃⟩ := partC_prime_step (ξ := ξ) (f := f)
    side 2 hr₂ (hp 3) (hd 2)
  obtain ⟨r₄, hr₄, h₄⟩ := partC_prime_step (ξ := ξ) (f := f)
    side 3 hr₃ (hp 4) (hd 3)
  refine ⟨r₄, ?_, ?_⟩
  · simpa [partC_prime_prefix_four side] using hr₄
  · calc
      lfppLen ξ f r₄ ≤ lfppLen ξ f r₃ + lfppLen ξ f (d 3) +
          lfppLen ξ f (p 4) := h₄
      _ ≤ (lfppLen ξ f r₂ + lfppLen ξ f (d 2) + lfppLen ξ f (p 3)) +
          lfppLen ξ f (d 3) + lfppLen ξ f (p 4) :=
        by gcongr
      _ ≤ ((lfppLen ξ f r₁ + lfppLen ξ f (d 1) + lfppLen ξ f (p 2)) +
          lfppLen ξ f (d 2) + lfppLen ξ f (p 3)) +
          lfppLen ξ f (d 3) + lfppLen ξ f (p 4) :=
        by gcongr
      _ ≤ (((lfppLen ξ f (p 0) + lfppLen ξ f (d 0) + lfppLen ξ f (p 1)) +
          lfppLen ξ f (d 1) + lfppLen ξ f (p 2)) +
          lfppLen ξ f (d 2) + lfppLen ξ f (p 3)) +
          lfppLen ξ f (d 3) + lfppLen ξ f (p 4) := by
        gcongr

end SupercriticalLQGUniqueness.B2.DG20Conc
