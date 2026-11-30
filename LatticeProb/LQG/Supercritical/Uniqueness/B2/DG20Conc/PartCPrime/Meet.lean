/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPrimeMeet at commit fdb5cad; only the module paths of local imports are changed; redundant tactic steps are removed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.JoinClip

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF

theorem partC_prime_prefix_meets_join (side : Fin 4) (i : Fin 4)
    {p d : ℝ → ℂ}
    (hp : AdmPath (partCPrimePrefixRect side (partCPrimeFin4AsFin5 i)).toSet
      (partCPrimePrefixRect side (partCPrimeFin4AsFin5 i)).side₁
      (partCPrimePrefixRect side (partCPrimeFin4AsFin5 i)).side₂ p)
    (hd : AdmPath (partCPrimeJoinMidRect side i).toSet
      (partCPrimeJoinMidRect side i).side₁
      (partCPrimeJoinMidRect side i).side₂ d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p s = d t := by
  fin_cases side
  · (apply hv_meet (H := partCPrimePrefixRect 0 (partCPrimeFin4AsFin5 i))
        (V := partCPrimeJoinMidRect 0 i) <;>
        first | assumption | (norm_num [partCPrimeFin4AsFin5, partCPrimePrefixRect, partCPrimeJoinMidRect] <;> (first | positivity | linarith)))
  · (apply hv_meet (H := partCPrimePrefixRect 1 (partCPrimeFin4AsFin5 i))
        (V := partCPrimeJoinMidRect 1 i) <;>
        first | assumption | (norm_num [partCPrimeFin4AsFin5, partCPrimePrefixRect, partCPrimeJoinMidRect] <;> (first | positivity | linarith)))
  · have h : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        d s = p t := by
      (apply hv_meet (H := partCPrimeJoinMidRect 2 i)
          (V := partCPrimePrefixRect 2 (partCPrimeFin4AsFin5 i)) <;>
          first | assumption | (norm_num [partCPrimeFin4AsFin5, partCPrimePrefixRect, partCPrimeJoinMidRect] <;> (first | positivity | linarith)))
    obtain ⟨s, hs, t, ht, heq⟩ := h
    exact ⟨t, ht, s, hs, heq.symm⟩
  · have h : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        d s = p t := by
      (apply hv_meet (H := partCPrimeJoinMidRect 3 i)
          (V := partCPrimePrefixRect 3 (partCPrimeFin4AsFin5 i)) <;>
          first | assumption | (norm_num [partCPrimeFin4AsFin5, partCPrimePrefixRect, partCPrimeJoinMidRect] <;> (first | positivity | linarith)))
    obtain ⟨s, hs, t, ht, heq⟩ := h
    exact ⟨t, ht, s, hs, heq.symm⟩

theorem partC_prime_next_meets_join (side : Fin 4) (i : Fin 4)
    {q d : ℝ → ℂ}
    (hq : AdmPath (partCPrimeLongRect side i.succ).toSet
      (partCPrimeLongRect side i.succ).side₁
      (partCPrimeLongRect side i.succ).side₂ q)
    (hd : AdmPath (partCPrimeJoinMidRect side i).toSet
      (partCPrimeJoinMidRect side i).side₁
      (partCPrimeJoinMidRect side i).side₂ d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, q s = d t := by
  fin_cases side
  · (apply hv_meet (H := partCPrimeLongRect 0 i.succ)
        (V := partCPrimeJoinMidRect 0 i) <;>
        first | assumption | (norm_num [partCPrimeLongRect, partCPrimeJoinMidRect]))
  · (apply hv_meet (H := partCPrimeLongRect 1 i.succ)
        (V := partCPrimeJoinMidRect 1 i) <;>
        first | assumption | (norm_num [partCPrimeLongRect, partCPrimeJoinMidRect]))
  · have h : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        d s = q t := by
      (apply hv_meet (H := partCPrimeJoinMidRect 2 i)
          (V := partCPrimeLongRect 2 i.succ) <;>
          first | assumption | (norm_num [partCPrimeLongRect, partCPrimeJoinMidRect]))
    obtain ⟨s, hs, t, ht, heq⟩ := h
    exact ⟨t, ht, s, hs, heq.symm⟩
  · have h : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        d s = q t := by
      (apply hv_meet (H := partCPrimeJoinMidRect 3 i)
          (V := partCPrimeLongRect 3 i.succ) <;>
          first | assumption | (norm_num [partCPrimeLongRect, partCPrimeJoinMidRect]))
    obtain ⟨s, hs, t, ht, heq⟩ := h
    exact ⟨t, ht, s, hs, heq.symm⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
