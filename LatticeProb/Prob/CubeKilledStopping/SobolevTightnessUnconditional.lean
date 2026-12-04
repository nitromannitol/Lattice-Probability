import LatticeProb.Prob.CubeKilledStopping.SobolevTightness
import LatticeProb.Prob.CubeKilledStopping.ContinuumBesovTightnessProved

/-!
# Tightness in negative Sobolev norm from covariance decay, unconditional

`LatticeProb.CubeKilledStopping.sobolev_tightness` takes the tightness criterion of Furlan and
Mourrat, `LatticeProb.CubeKilledStopping.ContinuumBesovTightness`, as the explicit hypothesis
`hBesov`.  That criterion is proved as
`LatticeProb.CubeKilledStopping.continuumBesovTightness_holds`, so the lemma holds without it.
-/

open MeasureTheory ProbabilityTheory

/-- **Tightness in negative Sobolev norm from covariance decay** (`lem:sobolev-tightness` of the
divisible sandpile paper), with no cited hypothesis: for `0 < β < d`, a mean-zero
square-integrable lattice field `F_R` with `|Cov(F_R(x), F_R(y))| ≤ K (1 + |x - y|)^{-β}` for
every `R ≥ 1` has embedded pairings `R^{β/2} F_R^{(R)}` tight in `H^{-s}_loc(ℝ^d)` for every
`s > β/2`.  This is `LatticeProb.CubeKilledStopping.sobolev_tightness` with its hypothesis
`hBesov` supplied by `LatticeProb.CubeKilledStopping.continuumBesovTightness_holds`. -/
theorem LatticeProb.CubeKilledStopping.sobolev_tightness_unconditional
    (d : ℕ) (β K : ℝ) (hβ0 : 0 < β) (hβd : β < (d : ℝ))
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → LatticeProb.CubeKilledStopping.Site d → ℝ)
    (hmem : ∀ R : ℝ, 1 ≤ R → ∀ x : LatticeProb.CubeKilledStopping.Site d,
      MemLp (fun ω => F R ω x) 2 P)
    (hmean : ∀ R : ℝ, 1 ≤ R → ∀ x : LatticeProb.CubeKilledStopping.Site d, ∫ ω, F R ω x ∂P = 0)
    (hcov : ∀ R : ℝ, 1 ≤ R → ∀ x y : LatticeProb.CubeKilledStopping.Site d,
      |covariance (fun ω => F R ω x) (fun ω => F R ω y) P| ≤
        K * (1 + LatticeProb.CubeKilledStopping.SobolevTightness.latticeDist x y) ^ (-β))
    (s : ℝ) (hs : β / 2 < s) :
    LatticeProb.CubeKilledStopping.Continuum.TightInNegSobolev d s P
      (fun R ω φ => R ^ (β / 2) *
        LatticeProb.CubeKilledStopping.Continuum.latticePairing R (F R ω) φ) :=
  LatticeProb.CubeKilledStopping.sobolev_tightness d β K hβ0 hβd
    (LatticeProb.CubeKilledStopping.continuumBesovTightness_holds Ω) P F hmem hmean hcov s hs
