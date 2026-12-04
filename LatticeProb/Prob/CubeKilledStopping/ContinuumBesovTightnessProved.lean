import LatticeProb.Prob.CubeKilledStopping.ContinuumBesovTightness
import LatticeProb.Prob.MomentInequalities.NegSobolevTightness

/-!
# The Furlan–Mourrat tightness criterion, proved

`LatticeProb.CubeKilledStopping.ContinuumBesovTightness` states, as a `Prop`, the covariance
form of the tightness criterion of Furlan and Mourrat (Theorem 2.30, at `p = q = 2`) together
with the identification of `B^{-s,loc}_{2,2}(ℝ^d)` with `H^{-s}_loc(ℝ^d)`, in the form the
divisible sandpile paper invokes it.

The library proves the same statement as `LatticeProb.Sobolev.continuumBesovTightness_holds`
(`LatticeProb/Prob/MomentInequalities/NegSobolevTightness.lean`), for the `Prop`
`LatticeProb.Sobolev.ContinuumBesovTightnessStmt`, from a second-moment bound on the Fourier
`H^{-s}` energy.  The two `Prop`s have the same body: the space, the test functions, the
negative Sobolev norm and the bounded domains of `LatticeProb.CubeKilledStopping.Continuum` are
those of `LatticeProb.Sobolev`, and `LatticeProb.CubeKilledStopping.Continuum.TightInNegSobolev`
is written exactly as `LatticeProb.Sobolev.TightInNegSobolev`.  So the library theorem is a
proof of the cited `Prop` as it stands.
-/

/-- **The Furlan–Mourrat tightness criterion**, proved: a centred, square-integrable random
field on `ℝ^d` indexed by `R ≥ 1` whose covariance decays like `K (1 + R‖y - y'‖)^{-β}`, with
`0 < β < d`, has pairings `R^{β/2} ∫ u_R φ` tight in `H^{-s}_loc(ℝ^d)` for every `s > β/2`.
It is `LatticeProb.Sobolev.continuumBesovTightness_holds`, whose statement has the same body. -/
theorem LatticeProb.CubeKilledStopping.continuumBesovTightness_holds (Ω : Type*)
    [MeasurableSpace Ω] : LatticeProb.CubeKilledStopping.ContinuumBesovTightness Ω :=
  LatticeProb.Sobolev.continuumBesovTightness_holds Ω
