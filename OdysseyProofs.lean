import OdysseyProofs.Logic
import OdysseyProofs.Algebra
import OdysseyProofs.Finset
import OdysseyProofs.Natural
import OdysseyProofs.Sets
import OdysseyProofs.Functions
import OdysseyProofs.BigOps
import OdysseyProofs.Modes
import OdysseyProofs.Quantifiers
import OdysseyProofs.SetMaps
import OdysseyProofs.Distance
import OdysseyProofs.Invariants
import OdysseyProofs.Divisibility
import OdysseyProofs.Relations
import OdysseyProofs.LinearMaps
import OdysseyProofs.Gcd
import OdysseyProofs.Counting
import OdysseyProofs.Limits
import OdysseyProofs.GroupMaps
import OdysseyProofs.Congruences
import OdysseyProofs.Matrices
import OdysseyProofs.Binomial
import OdysseyProofs.Continuity
import OdysseyProofs.PrimeFactors
import OdysseyProofs.PolynomialRoots
import OdysseyProofs.Bases
import OdysseyProofs.QuotientRings
import OdysseyProofs.Derivatives
import OdysseyProofs.Integrals
import OdysseyProofs.FiniteEvents
import OdysseyProofs.Expectation
import OdysseyProofs.Decisions
import OdysseyProofs.LeastSquares
import OdysseyProofs.Fibonacci
import OdysseyProofs.ModularPowers
import OdysseyProofs.Partitions
import OdysseyProofs.Bijections
import OdysseyProofs.Conditioning
import OdysseyProofs.Covariance
import OdysseyProofs.ModelCounts
import OdysseyProofs.Incidence
import OdysseyProofs.MetricGeometry
import OdysseyProofs.Series
import OdysseyProofs.Determinants
import OdysseyProofs.RankNullity
import OdysseyProofs.GroupActions
import OdysseyProofs.CosetIndex
import OdysseyProofs.FormulaSemantics
import OdysseyProofs.Normalization
import OdysseyProofs.Compare

-- Reject direct and indirect imports of game solutions in the independent proof library.
run_cmd do
  for imported in (← Lean.getEnv).header.moduleNames do
    if (`Game).isPrefixOf imported then
      throwError "Independent proofs import a game solution module: {imported}"
