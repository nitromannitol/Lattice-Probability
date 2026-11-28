import LatticeProb.Percolation.ProductDomination.Basic
import LatticeProb.Percolation.ProductDomination.Defs
import LatticeProb.Percolation.ProductDomination.DependencyGraph
import LatticeProb.Percolation.ProductDomination.LocalLemma
import LatticeProb.Percolation.ProductDomination.Thin
import LatticeProb.Percolation.ProductDomination.Domination
import LatticeProb.Percolation.ProductDomination.DominationCouple
import LatticeProb.Percolation.ProductDomination.DominationFinite
import LatticeProb.Percolation.ProductDomination.Cylinder
import LatticeProb.Percolation.ProductDomination.UpHull
import LatticeProb.Percolation.ProductDomination.General
import LatticeProb.Percolation.ProductDomination.Countable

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
