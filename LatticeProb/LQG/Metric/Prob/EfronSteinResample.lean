/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module LQGMetric.Prob.EfronSteinResample at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.Prob.MomentInequalities.EfronSteinSigmaResample
import LatticeProb.LQG.Metric.Prob.EfronStein
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Efron–Stein inequality: resampling forms (abstract identity)

The identity behind the resampling form of Efron–Stein: if `F` is a function of `(Z, X_i)`,
`F'` the same function of `(Z, X'_i)` with `X'_i` an independent copy of `X_i`, then
`E[(F - E[F | Z])²] = ½ E[(F' - F)²]` (`es_resample_identity`), and, by the symmetry of
`(F, F')`, `½ E[(F' - F)²] = E[(F' - F)_+²]` (`es_half_sq_eq_posPart_sq`).

Source: R. van Handel, *Probability in High Dimension* (lecture notes, Princeton, 2016), §2.1
(the Efron–Stein inequality in the form `Var f ≤ ½ ∑ E[(f - f^{(i)})²]`,
via `Var_i f = ½ E_i[(f - f^{(i)})²]` for an independent copy); Boucheron–Lugosi–Massart,
*Concentration Inequalities* (OUP 2013), Thm 3.1 and the remark after it (positive-part form,
used in DDDF (5.58), arXiv:1904.08021 `tightness.tex` lines 1081–1090, and LM (5.3)–(5.4),
arXiv:1905.00379 `local-metrics-final.tex` lines 1017–1025).

Here everything is stated with σ-algebras: `A = σ(Z)`, `U = σ(X_i)`, `U' = σ(X'_i)`, and the two
consequences of "`(Z, X'_i)` has the law of `(Z, X_i)`" that the proof uses are hypotheses
(`E F'² = E F²` and `∫_s F' = ∫_s F` for `s ∈ A`); the concrete random-variable version is in
`LQGMetric.Prob.EfronSteinCopy`.

The theorems of this file are proved by the theorems of the same name in `LatticeProb.Prob.MomentInequalities.EfronSteinSigmaResample`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace LQGMetric

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- `E[(F - E[F | A])²] = E[F²] - E[E[F | A]²]`. -/
lemma es_integral_sub_condExp_sq [IsProbabilityMeasure μ] {A : MeasurableSpace Ω} (hA : A ≤ m₀)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    ∫ ω, (F ω - μ[F | A] ω) ^ 2 ∂μ = ∫ ω, F ω ^ 2 ∂μ - ∫ ω, (μ[F | A] ω) ^ 2 ∂μ :=
  LatticeProb.es_integral_sub_condExp_sq hA hF

/-- **Resampling identity.** Let `A, U, U'` be sub-σ-algebras with `U'` independent of `A ⊔ U`,
`F ∈ L²` measurable w.r.t. `A ⊔ U`, `F' ∈ L²` measurable w.r.t. `A ⊔ U'`, with `E F'² = E F²`
and `∫_s F' = ∫_s F` for `s ∈ A`. Then `E[(F - E[F | A])²] = ½ E[(F' - F)²]`. -/
theorem es_resample_identity [IsProbabilityMeasure μ] {A U U' : MeasurableSpace Ω}
    (hA : A ≤ m₀) (hU : U ≤ m₀) (hU' : U' ≤ m₀) (hind : Indep U' (A ⊔ U) μ) {F F' : Ω → ℝ}
    (hFm : StronglyMeasurable[A ⊔ U] F) (hF'm : StronglyMeasurable[A ⊔ U'] F')
    (hF : MemLp F 2 μ) (hF' : MemLp F' 2 μ)
    (hsq : ∫ ω, F' ω ^ 2 ∂μ = ∫ ω, F ω ^ 2 ∂μ)
    (hset : ∀ s, MeasurableSet[A] s → ∫ ω in s, F' ω ∂μ = ∫ ω in s, F ω ∂μ) :
    ∫ ω, (F ω - μ[F | A] ω) ^ 2 ∂μ = (1 / 2) * ∫ ω, (F' ω - F ω) ^ 2 ∂μ :=
  LatticeProb.es_resample_identity hA hU hU' hind hFm hF'm hF hF' hsq hset

/-- `½ x² = (x₊)²` on average, when `x = F' - F` is symmetric in law. -/
theorem es_half_sq_eq_posPart_sq [IsFiniteMeasure μ] {F F' : Ω → ℝ} (hF : MemLp F 2 μ)
    (hF' : MemLp F' 2 μ)
    (hsymm : ∫ ω, max (F' ω - F ω) 0 ^ 2 ∂μ = ∫ ω, max (F ω - F' ω) 0 ^ 2 ∂μ) :
    (1 / 2) * ∫ ω, (F' ω - F ω) ^ 2 ∂μ = ∫ ω, max (F' ω - F ω) 0 ^ 2 ∂μ :=
  LatticeProb.es_half_sq_eq_posPart_sq hF hF' hsymm

end LQGMetric
