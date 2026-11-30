/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPrimeFamily at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.Motion

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF

def partCPrimeFamilyU (j : Fin 36) : Circle :=
  let side : Fin 4 := ⟨j.val / 9, by omega⟩
  if j.val % 9 < 5 then partCPrimeLongMotionU side
  else partCPrimeJoinMotionU side

def partCPrimeFamilyC (j : Fin 36) : ℂ :=
  let side : Fin 4 := ⟨j.val / 9, by omega⟩
  if h : j.val % 9 < 5 then
    partCPrimeLongMotionC side ⟨j.val % 9, h⟩
  else partCPrimeJoinMotionC side ⟨j.val % 9 - 5, by omega⟩

def partCPrimeLongIndex (side : Fin 4) (i : Fin 5) : Fin 36 :=
  ⟨9 * side.val + i.val, by omega⟩

def partCPrimeJoinIndex (side : Fin 4) (i : Fin 4) : Fin 36 :=
  ⟨9 * side.val + 5 + i.val, by omega⟩

theorem partC_prime_family_long (side : Fin 4) (i : Fin 5) :
    partCPrimeFamilyU (partCPrimeLongIndex side i) =
        partCPrimeLongMotionU side ∧
    partCPrimeFamilyC (partCPrimeLongIndex side i) =
        partCPrimeLongMotionC side i := by
  have hdiv : (9 * side.val + i.val) / 9 = side.val := by omega
  have hmod : (9 * side.val + i.val) % 9 = i.val := by omega
  constructor <;>
    simp [partCPrimeFamilyU, partCPrimeFamilyC, partCPrimeLongIndex,
      hdiv, hmod, i.isLt]

theorem partC_prime_family_join (side : Fin 4) (i : Fin 4) :
    partCPrimeFamilyU (partCPrimeJoinIndex side i) =
        partCPrimeJoinMotionU side ∧
    partCPrimeFamilyC (partCPrimeJoinIndex side i) =
        partCPrimeJoinMotionC side i := by
  have hdiv : (9 * side.val + 5 + i.val) / 9 = side.val := by omega
  have hmod : (9 * side.val + 5 + i.val) % 9 = 5 + i.val := by omega
  have hnot : ¬ 5 + i.val < 5 := by omega
  constructor <;>
    simp [partCPrimeFamilyU, partCPrimeFamilyC, partCPrimeJoinIndex,
      hdiv, hmod, hnot]

theorem partC_prime_long_family_imp {ξ : ℝ} {f : ℂ → ℝ}
    (hf : Continuous f) {N b : ℝ} (hN : 36 ≤ N)
    (hlarge : ENNReal.ofReal (N * b) <
      (lfppContMetric ξ f hf).aroundDist partCPrimeAround
        partCPrimeInner partCPrimeOuter) :
    ∃ j : Fin 36,
      b < T20B.mrectLen ξ f 3 (partCPrimeFamilyU j)
        (partCPrimeFamilyC j) 3 1 := by
  rcases partC_prime_long_imp hf hN hlarge with h | h
  · obtain ⟨side,i,hi⟩ := h
    refine ⟨partCPrimeLongIndex side i, ?_⟩
    rw [(partC_prime_family_long side i).1,
      (partC_prime_family_long side i).2, ← partC_prime_long_mrect ξ f side i]
    exact hi
  · obtain ⟨side,i,hi⟩ := h
    refine ⟨partCPrimeJoinIndex side i, ?_⟩
    rw [(partC_prime_family_join side i).1,
      (partC_prime_family_join side i).2, ← partC_prime_join_mrect ξ f side i]
    exact hi

end SupercriticalLQGUniqueness.B2.DG20Conc
