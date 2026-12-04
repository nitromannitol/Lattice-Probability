import LatticeProb.Percolation.ProductDomination.DependencyGraph
import LatticeProb.Percolation.ProductDomination.Countable

/-!
# Dependence graphs of fields of bits, unconditional

Three theorems of `LatticeProb/Percolation/ProductDomination/DependencyGraph.lean` take the
bounded-degree domination of Liggett, Schonmann and Stacey (Corollary 1.4 with Theorem 1.3),
`LatticeProb.Percolation.LSS.LiggettSchonmannStaceyBoundedDegree`, as the explicit hypothesis
`hLSSB`.  That domination is proved as `LatticeProb.Percolation.LSS.xlse_lss_bounded_degree`
(`LatticeProb/Percolation/ProductDomination/Countable.lean`), so each theorem holds without it.
-/

open MeasureTheory ProbabilityTheory LatticeProb

namespace LatticeProb.Percolation.LSS

/-- The bounded-degree domination applied to a graph of degree at most `D`: a field of bits
with that dependence graph and one-site probabilities at least `p` dominates the product
Bernoulli law of density `ρ < 1` on measurable increasing events.  This is `rn_lssb_apply` with
no cited hypothesis. -/
theorem rn_lssb_apply_unconditional
    {S : Type} [Countable S] (G : SimpleGraph S) (D : ℕ)
    (hdeg : ∀ s : S, (G.neighborSet s).Finite ∧ (G.neighborSet s).ncard ≤ D)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ μ : Measure (S → Bool), IsProbabilityMeasure μ →
      HasDependenceGraph G μ → (∀ s, ENNReal.ofReal p ≤ μ {ω | ω s = true}) →
      ∀ A : Set (S → Bool), MeasurableSet A → IsIncreasingSet A →
        bernoulliProduct S ρ A ≤ μ A :=
  rn_lssb_apply xlse_lss_bounded_degree G D hdeg ρ hρ0 hρ1

/-- **Domination of Bernoulli bond percolation by the good-edge field**, with no cited
hypothesis: if the bits `X x` are independent with marginals at least `q`, the bond field
`e ↦ X e.1 ∧ X (e.1 + e_{e.2})` dominates, on measurable increasing events, Bernoulli bond
percolation of any prescribed density `ρ < 1`, provided `q` is close enough to `1`.  This is
`rn_edge_dom` with `hLSSB` supplied by `xlse_lss_bounded_degree`. -/
theorem rn_edge_dom_unconditional
    (d : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ q : ℝ, q < 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Site d → Ω → Bool), (∀ x, Measurable (X x)) → iIndepFun X P →
      (∀ x, ENNReal.ofReal q ≤ P {ω | X x ω = true}) →
      ∀ A : Set (RnBond d → Bool), MeasurableSet A → IsIncreasingSet A →
        bernoulliProduct (RnBond d) ρ A ≤
          P {ω | (fun e : RnBond d => X e.1 ω && X (e.1 + unit e.2) ω) ∈ A} :=
  rn_edge_dom xlse_lss_bounded_degree d ρ hρ0 hρ1

/-- **Domination of Bernoulli site percolation by the site field of bond percolation**, with
no cited hypothesis: for `d ≥ 1` and `ρ₂ < 1` there is `r < 1` such that, for bond density
`ρ₁ ≥ r`, the field of sites all of whose incident bonds are open dominates Bernoulli site
percolation of density `ρ₂` on measurable increasing events.  This is `rn_site_dom` with
`hLSSB` supplied by `xlse_lss_bounded_degree`. -/
theorem rn_site_dom_unconditional
    (d : ℕ) (hd : 1 ≤ d) (ρ₂ : ℝ) (hρ0 : 0 ≤ ρ₂) (hρ1 : ρ₂ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ ρ₁ : ℝ, r ≤ ρ₁ → ρ₁ ≤ 1 →
      ∀ A : Set (Site d → Bool), MeasurableSet A → IsIncreasingSet A →
        bernoulliProduct (Site d) ρ₂ A ≤
          bondPercolation d ρ₁
            {ζ | (fun x : Site d => decide (∀ b ∈ rn_incident d x, ζ b = true)) ∈ A} :=
  rn_site_dom xlse_lss_bounded_degree d hd ρ₂ hρ0 hρ1

end LatticeProb.Percolation.LSS
