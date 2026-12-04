import LatticeProb.Prob.GaussianConcentrationAndLogSobolev.GaussianLogSobolevGeneral
import LatticeProb.Prob.GaussianConcentrationAndLogSobolev.MehlerSmoothing

/-!
# The tensorisation of the Ornstein–Uhlenbeck heat equation, unconditional

`LatticeProb.ouHeatEquationN_comp_eval` takes the one-dimensional heat equation of the
Ornstein–Uhlenbeck semigroup, `LatticeProb.OUHeatEquation`, as the explicit hypothesis `h1`.
That equation is proved as `LatticeProb.ouHeatEquation_holds`
(`LatticeProb/Prob/GaussianConcentrationAndLogSobolev/MehlerSmoothing.lean`), so the
tensorisation holds without it.
-/

namespace LatticeProb

/-- **The tensorisation of the heat equation**, with no hypothesis: on a function of one
coordinate, `∂_t P_t^{(n)} (g ∘ π_i) = L_n P_t^{(n)} (g ∘ π_i)` for `t > 0`, for every
`g ∈ C²` with compact support.  This is `ouHeatEquationN_comp_eval` with `h1` supplied by
`ouHeatEquation_holds`. -/
theorem ouHeatEquationN_comp_eval_unconditional (n : ℕ)
    (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∀ t : ℝ, 0 < t → ∀ x : Fin n → ℝ,
      HasDerivAt (fun s => ouSemigroupN n s (fun x' => g (x' i)) x)
        (ouGeneratorN n (ouSemigroupN n t (fun x' => g (x' i))) x) t :=
  ouHeatEquationN_comp_eval n ouHeatEquation_holds i g hg hgc

end LatticeProb
