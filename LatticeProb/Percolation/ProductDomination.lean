module

public import LatticeProb.Percolation.ProductDomination.Basic
public import LatticeProb.Percolation.ProductDomination.Defs
public import LatticeProb.Percolation.ProductDomination.DependencyGraph
public import LatticeProb.Percolation.ProductDomination.LocalLemma
public import LatticeProb.Percolation.ProductDomination.Thin
public import LatticeProb.Percolation.ProductDomination.Domination
public import LatticeProb.Percolation.ProductDomination.DominationCouple
public import LatticeProb.Percolation.ProductDomination.DominationFinite
public import LatticeProb.Percolation.ProductDomination.Cylinder
public import LatticeProb.Percolation.ProductDomination.UpHull
public import LatticeProb.Percolation.ProductDomination.General
public import LatticeProb.Percolation.ProductDomination.Countable

@[expose] public section

/-!
# Domination by product measures of Liggett, Schonmann and Stacey

Entry module for the domination theorems of T. M. Liggett, R. H. Schonmann and A. M. Stacey,
*Domination by product measures*, Ann. Probab. 25 (1997). It imports the vocabulary, the
statements and the proofs under `LatticeProb.Percolation.LSS.*`.

Ported from the Exploding-Sandpiles formalization, `Exploding/External/LSSBoundedDegreeProved.lean`.
-/

namespace LatticeProb.Percolation.LSS

/-- The bounded-degree domination of Liggett, Schonmann and Stacey, with no remaining
hypothesis: the statement `LiggettSchonmannStaceyBoundedDegree` is proved. -/
theorem lssBoundedDegree : LiggettSchonmannStaceyBoundedDegree :=
  xlse_lss_bounded_degree

end LatticeProb.Percolation.LSS
