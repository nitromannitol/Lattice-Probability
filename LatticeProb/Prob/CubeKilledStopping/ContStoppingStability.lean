-- Ported from Divisible-Sandpile-Percolation, Sandpile/External/ContStoppingStability.lean, commit 061ca74e.
import Mathlib
import LatticeProb.Prob.CubeKilledStopping.Continuum.Stopping
import LatticeProb.Prob.CubeKilledStopping.LocalCLT
import LatticeProb.Prob.CubeKilledStopping.Walk

/-!
# Optimal-stopping value stability under uniform reward convergence

External input: the stability of optimal-stopping values under uniform
convergence of bounded rewards, together with the invariance principle for the
stopped walk, in the form cited at `sandpile.tex:1900-1907`.  The paper proves
Theorem 1.3(i)(b) and, at the heart of that proof, writes:

  "Fix a continuous cutoff $\chi_A:\R^d\to[0,1]$ equal to one for $|y|\leq A$
   and zero for $|y|\geq2A$.  For fixed $A$, as $R\to\infty$ the
   optimal-stopping value for the first of the two bounded rewards
     $(s,y)\mapsto-\chi_A(y)Z_R^{\rm lin}((t_R/R^2-s)_+,y)$   and
     $(s,y)\mapsto-\chi_A(y)Z(T-s,y)$
   converges to the value for the second, uniformly for
   $(T,x)\in[T_-,T_+]\times K$.  This is the standard stability of
   optimal-stopping values under uniform convergence of bounded rewards and the
   invariance principle for the stopped walk
   \citep[Theorem~3 and Corollary~4]{CoquetToldo}."

The paper announces the same input in the introduction, at
`sandpile.tex:649`: "Below, when proving convergence of the discrete stopping
values to the Brownian value in dimensions one, two, and three, we use the
stability results of \citet*[Theorem~3 and Corollary~4]{CoquetToldo}."

The cited source is Coquet and Toldo, *Convergence of values in optimal
stopping and convergence of optimal stopping times*, Electronic Journal of
Probability 12 (2007), 207-228 (arXiv:math/0504318), Theorem 3 and Corollary 4.
Theorem 3 there concerns real-valued càdlàg processes `X^n` and `X` on one
probability space and a bounded continuous gain `γ` on `[0,T] × ℝ`: if `X^n`
converges to `X` in probability for the Skorokhod topology, the sequence
satisfies Aldous' criterion for tightness, and the natural filtrations of the
`X^n` are contained in the right-continuous filtration of `X` or converge to it
weakly, then the values `sup_τ E[γ(τ, X^n_τ)]` over stopping times of the
natural filtrations converge to `sup_τ E[γ(τ, X_τ)]`.  Corollary 4 lets the gain
vary with `n`: bounded continuous gains `γ^n` converging uniformly to `γ`.  The
paper applies them to the rescaled simple random walks and Brownian motion, with
the two displayed bounded rewards.  The statement below is the conclusion the
paper draws, for walks and a Brownian family that live on different spaces, in
dimension `d`.

It is proved in this repository as `LatticeProb.CubeKilledStopping.continuumStoppingStability_holds`.
The proof departs from the source: it does not follow Coquet and Toldo's argument, but reduces the
problem on all of `ℝ^d` to the proof of the cube-killed form
`LatticeProb.CubeKilledStopping.CubeStoppingStability`, which is ported from
Divisible-Sandpile-Percolation.  The upper bound for the lattice values is a theorem of the ported
modules (`LatticeProb.CubeKilledStopping.Stopping.eventually_grid_value_le_brownian_of_tendsto_horizon`).
For the lower bound the motion is localized in a large cube, at a small cost in the value, and
parabolic scaling turns that cube into the unit cube, so that the cube-killed lower bound applies
at a larger lattice scale
(`LatticeProb.CubeKilledStopping.Stopping.eventually_brownian_le_grid_value_of_tendsto_horizon`).
The convergence is then uniform in the horizon and the start by compactness.

Modelling.  The conclusion is the paper's, stated with the supremum over
`(T,x)\in[T_-,T_+]\times K` written in `\varepsilon`-`R_0` form, exactly as
`LatticeProb.CubeKilledStopping.LocalCLT` writes the local central limit theorem: for every
accuracy there is a threshold beyond which every admissible pair obeys the
bound.  Writing the supremum itself would introduce the junk value
`sSup \emptyset = 0` and the junk value of an unbounded supremum.

The reward at scale `R` is `G' R`, a function of a time in `[0,T_+]` and a
point of `\R^d`; the limit reward is `G`.  Boundedness of both families is the
source's hypothesis and is stated as a single bound valid for every scale, and
the convergence is uniform on `[0,T_+]\times\R^d`, which is what the paper's
`\chi_A`-truncated fields provide.  Continuity of the limit reward is the
source's hypothesis in Corollary 4 and is what the paper's own sentence calls
"the uniform continuity of the limiting reward".

The discrete value is `LatticeProb.CubeKilledStopping.stoppingSup ⌊R^2T⌋ ⌊Rx⌋ F`, the supremum of
`E_{⌊Rx⌋}F(τ, X)` over walk stopping times `τ ≤ ⌊R^2T⌋`, at the reward
`F(k, X) = G'_R((⌊R^2T⌋-k)/R^2, X_k/R)`; the rescaled site `X_k/R` is
`LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k)`, the same rescaling the local
central limit theorem uses.  The Brownian value is
`LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) P_B h T` at `h = -G`, since that
definition is `\sup_{\tau\leq T}\mathbf E_x[-h(T-\tau,B_\tau)]` and the paper's
value is `\sup_{\tau\leq T}\mathbf E_x[G(T-\tau,B_\tau)]`.

Mathlib 4.32 constructs no Brownian motion, so the Brownian side is quantified
over a space carrying the family `B` indexed by the starting point, with `B y`
started at `y`, exactly as in every other statement of the repository.  That
space is quantified over every universe, which is what the source asserts: Coquet
and Toldo prove the theorem on an arbitrary probability space, with no
restriction of size, and a statement of the paper whose own realization space is
bound at `Type u` can then invoke it there.

How the paper's two rewards instantiate it.  The paper's rewards are written
with the ELAPSED time as their argument and subtract it from the horizon inside;
`G` and `G'` here take the REMAINING time instead, so the paper's
`(s,y) \mapsto -\chi_A(y)Z_R^{\rm lin}((t_R/R^2-s)_+,y)` is `G' R s y =
-\chi_A(y)Z_R^{\rm lin}(s,y)` and its limit is `G s y = -\chi_A(y)Z(s,y)`.  With
those, the discrete value below is
`\sup_{\tau\leq t_R}\mathbf E_{x_R}[-\chi_A(X_\tau/R)Z_R^{\rm lin}((t_R-\tau)/R^2,X_\tau/R)]`,
which is the paper's, and the Brownian value is
`\sup_{\tau\leq T}\mathbf E_x[-\chi_A(B_\tau)Z(T-\tau,B_\tau)]`, which is also the
paper's; the two are the two sides of the paper's sentence.  The rewards are
negated because `brownianDiscount` is defined with the gain `-h`, and the same
negation appears on both sides, so no sign is lost.  Because the remaining time
is the argument, neither reward depends on the horizon, which is why `G` and
`G'` may be bound before `T`.

Why the uniform convergence is over all of `\R^d`.  The paper's field converges
only locally uniformly, but the rewards carry the cutoff `\chi_A`, which vanishes
outside the ball of radius `2A`; the difference of the two rewards is therefore
supported in a fixed compact set, on which locally uniform convergence is
uniform.  So the hypothesis is exactly what `prop:dlt4-heat-potential-invariance`
supplies for the truncated fields, not a strengthening of it.

Quantifier order.  The dimension comes first, then the Brownian realization,
then the horizons `T_-` and `T_+`, written `T₀` and `T₁`, and the compact set `K`, which the paper
fixes before the limit, then the two reward families, then the accuracy
`\varepsilon`, and last the threshold `R_0`.  The threshold therefore depends on
everything the paper allows it to depend on and on nothing else.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

/-- Stability of optimal-stopping values under uniform convergence of bounded
rewards, together with the invariance principle for the stopped walk
(`sandpile.tex:1900-1907`, `sandpile.tex:649`; Coquet-Toldo, Theorem 3 and
Corollary 4).  Proved as `LatticeProb.CubeKilledStopping.continuumStoppingStability_holds`. -/
def LatticeProb.CubeKilledStopping.ContinuumStoppingStability : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∀ (ΩB : Type u) [MeasurableSpace ΩB] (PB : Measure ΩB) [IsProbabilityMeasure PB]
      (B : LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ≥0 → ΩB → LatticeProb.CubeKilledStopping.Continuum.Space d),
      (∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d, LatticeProb.CubeKilledStopping.Continuum.IsBrownian d y (B y) PB) →
    ∀ T₀ T₁ : ℝ, 0 < T₀ → T₀ ≤ T₁ →
    ∀ K : Set (LatticeProb.CubeKilledStopping.Continuum.Space d), IsCompact K →
    ∀ G : ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ,
      Continuous (fun p : ℝ × LatticeProb.CubeKilledStopping.Continuum.Space d => G p.1 p.2) →
    ∀ G' : ℝ → ℝ → LatticeProb.CubeKilledStopping.Continuum.Space d → ℝ,
    ∀ M : ℝ,
      (∀ (s : ℝ) (y : LatticeProb.CubeKilledStopping.Continuum.Space d), |G s y| ≤ M) →
      (∀ (R s : ℝ) (y : LatticeProb.CubeKilledStopping.Continuum.Space d), |G' R s y| ≤ M) →
      (∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
        ∀ s ∈ Set.Icc (0 : ℝ) T₁, ∀ y : LatticeProb.CubeKilledStopping.Continuum.Space d,
          |G' R s y - G s y| ≤ ε) →
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∀ T ∈ Set.Icc T₀ T₁, ∀ x ∈ K,
          |LatticeProb.CubeKilledStopping.stoppingSup ⌊R ^ 2 * T⌋₊ (fun i => ⌊R * x i⌋)
                (fun (k : ℕ) (X : ℕ → LatticeProb.CubeKilledStopping.Site d) =>
                  G' R (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
                    (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) -
              LatticeProb.CubeKilledStopping.Continuum.brownianDiscount (B x) PB (fun s y => -G s y) T| ≤ ε
