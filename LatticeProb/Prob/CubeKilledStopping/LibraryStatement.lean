import LatticeProb.Graph.KilledStoppingStability
import LatticeProb.Graph.WalkAverage
import LatticeProb.Prob.CubeKilledStopping.Continuum.Stopping
import LatticeProb.Prob.CubeKilledStopping.Support.KillRep
import LatticeProb.Prob.CubeKilledStopping.Support.ExplKilledValue
import LatticeProb.Prob.CubeKilledStopping.MeanLocalization
import LatticeProb.Prob.CubeKilledStopping.LocalCLT
import LatticeProb.Prob.CubeKilledStopping.CubeStoppingStabilityProved

/-!
# The library statement of cube-killed stopping stability

This module proves `LatticeProb.CubeStopping.CubeStoppingStability`
(`LatticeProb/Graph/KilledStoppingStability.lean`), the library's form of the stability of
cube-killed optimal-stopping values (Coquet and Toldo, *Convergence of values in optimal
stopping and convergence of optimal stopping times*, Electronic Journal of Probability 12
(2007), Theorem 3 and Corollary 4, as the statement cites them).

The proof is the ported proof `LatticeProb.CubeKilledStopping.cubeStoppingStability_holds`
(`LatticeProb/Prob/CubeKilledStopping/CubeStoppingStabilityProved.lean`), a statement of the
same result in the vocabulary of the ported development.  Four bridge lemmas translate between
the two vocabularies; each is an unfolding or a short argument from existing lemmas:

* `isBrownian_of_isBrownianSpace`: the Brownian predicate `IsBrownianSpace` of this library gives
  the ported `IsBrownian` (the same three fields).
* `cubeDiscount_eq_brownianDiscountCube`: the cube-killed Brownian value `cubeDiscount` equals the
  ported `brownianDiscountCube`; both stopping classes are measurable-at-each-time classes of the
  same natural filtration levels.
* `killedRewardValue_eq_killedStoppingSup`: the killed value `Graph.killedRewardValue` on the
  lattice equals the ported `killedStoppingSup`, for rewards adapted to the path, using
  `walkExp_eq_integral` (`LatticeProb/Graph/WalkAverage.lean`); the reward of the statement is
  adapted.
* `latticeBox_eq_supBox`: the lattice box `latticeBox y R` equals the ported `supBox y R` for
  every real `R`.  The sites `floorSite R x` and `scaledSite R y` are the ported
  `fun i => ⌊R * x i⌋` and `Lclt.scaledSite R y` by definition.

The statement of `CubeStoppingStability` is unchanged.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace LatticeProb.CubeStopping

/-- Bridge 1.  A Brownian motion in the sense of `IsBrownianSpace` is a Brownian motion in the
sense of the ported `IsBrownian`: the two structures have the same three fields (start, coordinates,
independence). -/
theorem isBrownian_of_isBrownianSpace {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (h : IsBrownianSpace d x B P) :
    LatticeProb.CubeKilledStopping.Continuum.IsBrownian d x B P :=
  ⟨h.start, h.coord, h.indep⟩

/-- The stopping classes of the two vocabularies agree: the levels of `natFiltration B hB` and
those of the ported `brownianFiltration B` are the same sigma-algebras. -/
theorem isBrownianStopping_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : ∀ t, StronglyMeasurable (B t))
    (τ : Ω → ℝ≥0) :
    IsBrownianStopping B hB τ ↔
      LatticeProb.CubeKilledStopping.Continuum.IsBrownianStopping B τ :=
  (LatticeProb.CubeKilledStopping.Continuum.isBrownianStopping_iff_natFiltration B hB τ).symm

/-- The cube-killed payoff sets of the two vocabularies agree. -/
theorem cubePayoffs_eq_cubeStoppingPayoffs {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : ∀ t, StronglyMeasurable (B t))
    (P : Measure Ω) (h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T L : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    cubePayoffs B hB P h T L u =
      LatticeProb.CubeKilledStopping.Continuum.cubeStoppingPayoffs B P h T L u := by
  ext a
  constructor
  · rintro ⟨τ, hτ, hτT, hc, ha⟩
    exact ⟨τ, (isBrownianStopping_iff B hB τ).1 hτ, hτT, hc, ha⟩
  · rintro ⟨τ, hτ, hτT, hc, ha⟩
    exact ⟨τ, (isBrownianStopping_iff B hB τ).2 hτ, hτT, hc, ha⟩

/-- Bridge 2.  The cube-killed Brownian value `cubeDiscount` is the ported
`brownianDiscountCube`. -/
theorem cubeDiscount_eq_brownianDiscountCube {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : ∀ t, StronglyMeasurable (B t))
    (P : Measure Ω) (h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T L : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    cubeDiscount B hB P h T L u =
      LatticeProb.CubeKilledStopping.Continuum.brownianDiscountCube B P h T L u := by
  rw [cubeDiscount, LatticeProb.CubeKilledStopping.Continuum.brownianDiscountCube_eq_sSup,
    cubePayoffs_eq_cubeStoppingPayoffs]

/-- The law of the walk of the ported development is the library's `siteWalkLaw`. -/
theorem walkLaw_eq_siteWalkLaw {d : ℕ} (x : Site d) :
    LatticeProb.CubeKilledStopping.walkLaw d x = siteWalkLaw d x := rfl

/-- A stopped adapted reward depends only on the path up to the horizon. -/
theorem stoppedReward_dependsUpTo {d : ℕ} (F : ℕ → (ℕ → Site d) → ℝ) (n : ℕ)
    (hF : ∀ k ≤ n, ∀ X Y : ℕ → Site d, (∀ j ≤ k, X j = Y j) → F k X = F k Y)
    {τ : (ℕ → Site d) → ℕ} (hτ : Graph.IsStopping τ) (hτn : ∀ X, τ X ≤ n) :
    ∀ X Y : ℕ → Site d, (∀ j ≤ n, X j = Y j) → F (τ X) X = F (τ Y) Y := by
  intro X Y hXY
  have heq : τ Y = τ X := hτ (τ X) X Y (fun j hj => hXY j (hj.trans (hτn X))) rfl
  rw [heq]
  exact hF (τ X) (hτn X) X Y (fun j hj => hXY j (hj.trans (hτn X)))

/-- The killed payoff sets of the two vocabularies agree, for a reward adapted to the path. -/
theorem killedRewardValues_eq_killedSet {d : ℕ} [NeZero d] (D : Set (Site d))
    (F : ℕ → (ℕ → Site d) → ℝ) (n : ℕ) (x : Site d)
    (hF : ∀ k ≤ n, ∀ X Y : ℕ → Site d, (∀ j ≤ k, X j = Y j) → F k X = F k Y) :
    Graph.killedRewardValues (lattice d) D F n x =
      LatticeProb.CubeKilledStopping.killedSet D n x F := by
  ext a
  constructor
  · rintro ⟨τ, hτ, hτn, hkill, rfl⟩
    exact ⟨τ, hτ, hτn, hkill,
      walkExp_eq_integral n x _ (stoppedReward_dependsUpTo F n hF hτ hτn)⟩
  · rintro ⟨τ, hτ, hτn, hkill, rfl⟩
    exact ⟨τ, hτ, hτn, hkill,
      (walkExp_eq_integral n x _ (stoppedReward_dependsUpTo F n hF hτ hτn)).symm⟩

/-- Bridge 3.  The killed value `Graph.killedRewardValue` on the lattice is the ported
`killedStoppingSup`, for a reward adapted to the path. -/
theorem killedRewardValue_eq_killedStoppingSup {d : ℕ} [NeZero d] (D : Set (Site d))
    (F : ℕ → (ℕ → Site d) → ℝ) (n : ℕ) (x : Site d)
    (hF : ∀ k ≤ n, ∀ X Y : ℕ → Site d, (∀ j ≤ k, X j = Y j) → F k X = F k Y) :
    Graph.killedRewardValue (lattice d) D F n x =
      LatticeProb.CubeKilledStopping.killedStoppingSup D n x F := by
  rw [Graph.killedRewardValue_eq_sSup,
    LatticeProb.CubeKilledStopping.killedStoppingSup_eq_sSup,
    killedRewardValues_eq_killedSet D F n x hF]

/-- Bridge 4.  The lattice box `latticeBox y R` is the ported `supBox y R`, for every real
radius `R`: for integers `m`, `(m : ℝ) ≤ R` holds exactly when `m ≤ ⌊R⌋`. -/
theorem latticeBox_eq_supBox {d : ℕ} (y : Site d) (R : ℝ) :
    latticeBox y R = LatticeProb.CubeKilledStopping.supBox y R := by
  ext z
  show (∀ i, |(z i : ℝ) - (y i : ℝ)| ≤ R) ↔ ∀ i, |z i - y i| ≤ ⌊R⌋
  constructor
  · intro h i
    apply Int.le_floor.mpr
    exact_mod_cast h i
  · intro h i
    have hi := Int.le_floor.mp (h i)
    exact_mod_cast hi

/-- The killed value of the statement's reward, in the two vocabularies.  The reward
`k, X ↦ G' R ((⌊R² T⌋₊ - k) / R²) (scaledSite R (X k))` depends on the path only through `X k`,
so it is adapted. -/
theorem killedValue_cube_eq {d : ℕ} [NeZero d]
    (G' : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (R T : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Graph.killedRewardValue (lattice d) (latticeBox (floorSite R x) R)
        (fun (k : ℕ) (X : ℕ → Site d) =>
          G' R (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2) (scaledSite R (X k)))
        ⌊R ^ 2 * T⌋₊ (floorSite R x)
      = LatticeProb.CubeKilledStopping.killedStoppingSup
          (LatticeProb.CubeKilledStopping.supBox (fun i => ⌊R * x i⌋) R)
          ⌊R ^ 2 * T⌋₊ (fun i => ⌊R * x i⌋)
          (fun (k : ℕ) (X : ℕ → Site d) =>
            G' R (((⌊R ^ 2 * T⌋₊ : ℕ) - (k : ℝ)) / R ^ 2)
              (LatticeProb.CubeKilledStopping.Lclt.scaledSite R (X k))) := by
  refine (killedRewardValue_eq_killedStoppingSup _ _ _ _ ?_).trans ?_
  · intro k _ X Y hXY
    rw [hXY k le_rfl]
  · rw [latticeBox_eq_supBox]
    rfl

/-- **The library statement of cube-killed optimal-stopping stability**, proved from the ported
proof `LatticeProb.CubeKilledStopping.cubeStoppingStability_holds` through the four bridges. -/
theorem cubeStoppingStability_holds : CubeStoppingStability := by
  intro d hd ΩB _ PB _ B hBrown hBsm T₀ T₁ hT₀ hT K hK G hG G' M hGM hG'M hconv ε hε
  have : NeZero d := ⟨by omega⟩
  obtain ⟨R₀, hR₀, hR⟩ := LatticeProb.CubeKilledStopping.cubeStoppingStability_holds d hd ΩB PB B
    (fun y => isBrownian_of_isBrownianSpace (hBrown y))
    T₀ T₁ hT₀ hT K hK G hG G' M hGM hG'M hconv ε hε
  refine ⟨R₀, hR₀, fun R hRR T hTT x hx => ?_⟩
  have key := hR R hRR T hTT x hx
  rw [killedValue_cube_eq G' R T x, cubeDiscount_eq_brownianDiscountCube (B x) (hBsm x) PB]
  exact key

end LatticeProb.CubeStopping

end
