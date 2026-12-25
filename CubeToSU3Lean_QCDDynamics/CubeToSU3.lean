import CubeToSU3.Anomalies
import CubeToSU3.Core
import CubeToSU3.Cube
import CubeToSU3.QianKunAxis
import CubeToSU3.AnomalyLedger
import CubeToSU3.CG.Convention
import CubeToSU3.CG.BCJ
import CubeToSU3.CG.Fundamental
import CubeToSU3.CG.Baryon
import CubeToSU3.CG.Gluons
import CubeToSU3.CG.SpringRing
import CubeToSU3.CG.HuckelRing
import CubeToSU3.CG.Meson
import CubeToSU3.CG.NonlinearColour
import CubeToSU3.CG.LatticeLaplacian
import CubeToSU3.CG.ColourFactors
import CubeToSU3.CompactSU3
import CubeToSU3.CompactSU3Real
import CubeToSU3.SU3Group
import CubeToSU3.SU3Global
import CubeToSU3.QCDKinematics
import CubeToSU3.QCDDynamics
import CubeToSU3.Clifford
import CubeToSU3.ClosedWalks
import CubeToSU3.CrossProduct
import CubeToSU3.CubeFlavourNoGo
import CubeToSU3.DimensionlessComparison
import CubeToSU3.Flavour
import CubeToSU3.GaugeTheory
import CubeToSU3.GaugeGlobal
import CubeToSU3.GaugeLocal
import CubeToSU3.Hexagon
import CubeToSU3.LatticeGauge
import CubeToSU3.LatticeNonFlat
import CubeToSU3.PhysicsInputs
import CubeToSU3.Rejected
import CubeToSU3.RootMatch
import CubeToSU3.CubeInD
import CubeToSU3.CubeQubits
import CubeToSU3.SU3Surjectivity
import CubeToSU3.SU3SpectralStage1
import CubeToSU3.SU3SpectralStage2
import CubeToSU3.SU3SpectralStage3
import CubeToSU3.SU3SpectralStage4
import CubeToSU3.SU3SpectralStage5
import CubeToSU3.WeightFlow
import CubeToSU3.RGBridge
import CubeToSU3.Weyl
import CubeToSU3.WeylReal
import CubeToSU3.WilsonAction
import CubeToSU3.YouNian
import CubeToSU3.YouNianGray
import CubeToSU3.YouNianThreeSystems
import CubeToSU3.LinkFromD
import CubeToSU3.ExpStage1
import CubeToSU3.ExpStage2
import CubeToSU3.Hexagram
import CubeToSU3.Hexagram64
import CubeToSU3.JingFang
import CubeToSU3.Weights
import CubeToSU3.DaguaCube
import CubeToSU3.CubeS4
import CubeToSU3.WeylS4
import CubeToSU3.CubeInDSpectrum
import CubeToSU3.HermitianCommutant
import CubeToSU3.CubeGeneratesSu3
import CubeToSU3.FlavourA4
import CubeToSU3.FlyingStar
import CubeToSU3.MesonNonet
import CubeToSU3.RingNine
import CubeToSU3.RootCycle

/-!
# CubeToSU3 complete import root

This root imports **every** source module of the project, so that a plain
`lake build` checks the whole development and `CubeToSU3.Check` audits the
same module graph.  Before this revision the default target covered only a
subset of the source modules; in particular `SU3SpectralStage5` (the unconditional
`expSU3_surjective`), `RootMatch`, `Weights`, the lattice and gauge layers,
`LinkFromD`, `ExpStage1`/`ExpStage2` and `CG.Meson`/`CG.Gluons` were not
built by default.

Imports are listed in dependency order.  The older partial aggregator
`CubeToSU3.CubeToSU3` is no longer imported: every module it listed is
imported here directly.

Deliberately **not** imported: `CubeToSU3.Check` (it imports this root) and
the diagnostic `CubeToSU3.ProbeExp`.

External physical inputs are declared as opaque propositions in
`PhysicsInputs` and `AnomalyLedger` (eleven `axiom`s in total).  Mathematical
theorems that do not mention them do not depend on them; `#print axioms`
in `Check` shows this per theorem.

Lean requires every `import` command to precede this module documentation.
-/
