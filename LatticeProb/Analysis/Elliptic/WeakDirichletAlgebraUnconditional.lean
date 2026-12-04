import LatticeProb.Analysis.Elliptic.WeakDirichletAlgebra
import LatticeProb.Analysis.Elliptic.WeakHomogeneousUniquenessProved

/-!
# Uniqueness of weak solutions with the same data, unconditional

`LatticeProb.Elliptic.WeakDirichlet.IsWeakSolution.eq_of_same_data` takes Corollary 8.2 of
Gilbarg–Trudinger, `LatticeProb.External.GilbargTrudingerWeakHomogeneousUniqueness`, as the
explicit hypothesis `hGT`.  That corollary is proved as
`LatticeProb.External.gilbargTrudingerWeakHomogeneousUniqueness_holds`, so the uniqueness holds
without it.
-/

namespace LatticeProb.Elliptic.WeakDirichlet

variable {d : ℕ} {U : Set (Fin d → ℝ)}

/-- **Uniqueness of weak solutions with the same data**, with no cited hypothesis: on a bounded
connected open set, two `H¹₀` weak solutions `IsWeakSolution U μ a₀ f` with the same `μ ≥ 0`,
`a₀ > 0` and `f` are equal.  This is `IsWeakSolution.eq_of_same_data` with `hGT` supplied by
`LatticeProb.External.gilbargTrudingerWeakHomogeneousUniqueness_holds`. -/
theorem IsWeakSolution.eq_of_same_data_unconditional
    (hd : 0 < d) (hopen : IsOpen U) (hconn : IsConnected U)
    (hbounded : Bornology.IsBounded U) {μ a₀ : ℝ} (ha : 0 < a₀) (hμ : 0 ≤ μ)
    {f : (Fin d → ℝ) → ℝ} {u v : H10 U}
    (hu : IsWeakSolution U μ a₀ f u) (hv : IsWeakSolution U μ a₀ f v) : u = v :=
  IsWeakSolution.eq_of_same_data
    LatticeProb.External.gilbargTrudingerWeakHomogeneousUniqueness_holds hd hopen hconn
    hbounded ha hμ hu hv

end LatticeProb.Elliptic.WeakDirichlet
