/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Prob.BinomialTail at commit 31e7483; only the module paths of local imports are changed, unused simp arguments are removed. -/
import LatticeProb.Prob.BernsteinMomentBounds.BinomialTail
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Binomial lower-tail (Chernoff) bound and Hoeffding's lemma for a Bernoulli variable

* `LQGMetric.binomial_lower_tail` — **MQ Lemma 2.6 = LM Lemma 3.5**
  (Miller–Qian, *Geodesics in Brownian surfaces*, arXiv:1812.03913, Lemma 2.6;
  Gwynne–Miller, *Local metrics of the GFF*, arXiv:1905.00379, Lemma 3.5,
  `local-metrics-final.tex` lines 712–719): for `B_n ~ Bin(n, p)`, `p ∈ (0,1)`, `α ∈ (0,p)`,
  `P[B_n < α n] ≤ ((1-p)/(1-α))^n ((1-α)p/(α(1-p)))^{αn} = e^{-c_{p,α} n}`, with
  `c_{p,α} > 0` (`binomTailRate_pos`) and `c_{p,α} → ∞` as `p → 1` (`tendsto_binomTailRate`).
  Proof: the standard exponential Markov (Chernoff) bound with the optimal parameter
  `e^{-λ} = α(1-p)/((1-α)p)` (the proof MQ refer to; binomial theorem `add_pow`).
* `LQGMetric.bernoulli_hoeffding` — Hoeffding's lemma for a Bernoulli variable,
  `1 - q + q e^{-λ} ≤ exp(-λ q + λ²/8)`, obtained from mathlib's Hoeffding lemma
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` applied to `Ber(1,0,q)`.

The theorems of this file are proved by the theorems of the same name in `LatticeProb.Prob.BernsteinMomentBounds.BinomialTail`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped unitInterval

namespace LQGMetric

/-- **Hoeffding's lemma for a Bernoulli variable**: for `q ∈ [0,1]` and `λ : ℝ`,
`1 - q + q e^{-λ} ≤ exp(-λ q + λ²/8)`. From mathlib's Hoeffding lemma
(`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) applied to `x ↦ x - q` under `Ber(1,0,q)`. -/
theorem bernoulli_hoeffding {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (l : ℝ) :
    1 - q + q * Real.exp (-l) ≤ Real.exp (-l * q + l ^ 2 / 8) :=
  LatticeProb.bernoulli_hoeffding hq0 hq1 l

end LQGMetric
