/-
  SeamIsotropy — Pure-Core Lean 4 (v4.35.0) Companion Formalization for
  Self-Dual Code Classification of Pure-Cubic Isotropy Floors (OP5) and
  Single-Ancilla Z[w] Seam-Rigidity & Bucket-Splice Stratification (OP4).

  Pure-core Lean 4 (v4.35.0): no mathlib; constructive kernel proofs strictly
  within [propext, Quot.sound] (choice-free across all declarations).
-/

-- Shared Core & OP5 Modules (8 modules)
import SeamIsotropy.BitSpace
import SeamIsotropy.ParityMoments
import SeamIsotropy.RectGaussian
import SeamIsotropy.SelfDualEmbedding
import SeamIsotropy.LineCubicAllN
import SeamIsotropy.SliceRankGriesmer
import SeamIsotropy.TriorthogonalBridge
import SeamIsotropy.WitnessCerts

-- OP4 Modules (5 modules)
import SeamIsotropy.Z8Ring
import SeamIsotropy.BucketSplice
import SeamIsotropy.QuadSplitting
import SeamIsotropy.WireRankAndStrata
import SeamIsotropy.OP4Witnesses
