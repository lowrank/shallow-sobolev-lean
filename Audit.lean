module

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import all Solution
import all ShallowSobolev
import all ShallowSobolev.Aliases
import all ShallowSobolev.AngularMeasure
import all ShallowSobolev.AngularModes
import all ShallowSobolev.AtomicInterpolation
import all ShallowSobolev.AveragedComparison
import all ShallowSobolev.BandCoordinates
import all ShallowSobolev.BandNetwork
import all ShallowSobolev.BandPairing
import all ShallowSobolev.BandRidges
import all ShallowSobolev.BandSelection
import all ShallowSobolev.Bands
import all ShallowSobolev.Budget
import all ShallowSobolev.CarrierEnergy
import all ShallowSobolev.CarrierFunctional
import all ShallowSobolev.CarrierLift
import all ShallowSobolev.CarrierSpectrum
import all ShallowSobolev.CellCounts
import all ShallowSobolev.CellJet
import all ShallowSobolev.CellLeakage
import all ShallowSobolev.CellSupport
import all ShallowSobolev.CellTensor
import all ShallowSobolev.ChartCutoff
import all ShallowSobolev.ChartDecay
import all ShallowSobolev.ChartResponse
import all ShallowSobolev.CombinedBudget
import all ShallowSobolev.CommonGrid
import all ShallowSobolev.ConeBandNorm
import all ShallowSobolev.ConeError
import all ShallowSobolev.ConeInversion
import all ShallowSobolev.ConeMoments
import all ShallowSobolev.ConePairing
import all ShallowSobolev.ConeSummability
import all ShallowSobolev.ConeSynthesis
import all ShallowSobolev.ConeTest
import all ShallowSobolev.CriticalConeComparison
import all ShallowSobolev.CriticalGridFamily
import all ShallowSobolev.CriticalPairing
import all ShallowSobolev.CriticalSeparator
import all ShallowSobolev.CriticalTarget
import all ShallowSobolev.DiagonalResponse
import all ShallowSobolev.DirectionalJet
import all ShallowSobolev.DyadicProjection
import all ShallowSobolev.Endpoint
import all ShallowSobolev.EndpointDensity
import all ShallowSobolev.FamilyPairing
import all ShallowSobolev.FiniteConeTest
import all ShallowSobolev.FourierBands
import all ShallowSobolev.FourierSlice
import all ShallowSobolev.FourierSpline
import all ShallowSobolev.FrozenCell
import all ShallowSobolev.FrozenFamily
import all ShallowSobolev.FullConeError
import all ShallowSobolev.GridBandLeakage
import all ShallowSobolev.GridBandTest
import all ShallowSobolev.GridBudget
import all ShallowSobolev.GridCells
import all ShallowSobolev.GridDecay
import all ShallowSobolev.GridDiagonal
import all ShallowSobolev.GridFamilyEnergy
import all ShallowSobolev.GridFourier
import all ShallowSobolev.GridPacket
import all ShallowSobolev.GridPhysical
import all ShallowSobolev.GridSpectrum
import all ShallowSobolev.GridTest
import all ShallowSobolev.GridVolume
import all ShallowSobolev.GridWindow
import all ShallowSobolev.HeavyGrid
import all ShallowSobolev.Hyperplanes
import all ShallowSobolev.LacunaryEnergy
import all ShallowSobolev.LocalFourier
import all ShallowSobolev.Lower
import all ShallowSobolev.MaskLeakage
import all ShallowSobolev.MaskedPacket
import all ShallowSobolev.MixedDirections
import all ShallowSobolev.MixedGridEnergy
import all ShallowSobolev.MixedProfile
import all ShallowSobolev.MixturePairing
import all ShallowSobolev.ModulatedModes
import all ShallowSobolev.ModulatedTest
import all ShallowSobolev.MomentCorrection
import all ShallowSobolev.Monomial
import all ShallowSobolev.MultiscaleCone
import all ShallowSobolev.NodeFlatness
import all ShallowSobolev.NodeMask
import all ShallowSobolev.NodePolynomial
import all ShallowSobolev.OffsetBernstein
import all ShallowSobolev.OffsetEnergy
import all ShallowSobolev.OffsetFilter
import all ShallowSobolev.OffsetFourier
import all ShallowSobolev.OffsetGrouping
import all ShallowSobolev.OffsetInterpolation
import all ShallowSobolev.OffsetPrimitive
import all ShallowSobolev.OneBand
import all ShallowSobolev.OneFrequencyLift
import all ShallowSobolev.PacketGeometry
import all ShallowSobolev.PacketLeakage
import all ShallowSobolev.PeriodicCell
import all ShallowSobolev.PeriodicExtension
import all ShallowSobolev.PolarInversion
import all ShallowSobolev.Problem
import all ShallowSobolev.ProfileEnergy
import all ShallowSobolev.RadialLift
import all ShallowSobolev.RadialPolynomial
import all ShallowSobolev.RadialPower
import all ShallowSobolev.Radon
import all ShallowSobolev.RadonNorm
import all ShallowSobolev.RadonPairing
import all ShallowSobolev.RankResponse
import all ShallowSobolev.Rates
import all ShallowSobolev.RawCarrier
import all ShallowSobolev.ReflectedNodes
import all ShallowSobolev.RidgeBudget
import all ShallowSobolev.RidgeSynthesis
import all ShallowSobolev.Saturation
import all ShallowSobolev.ScaledBudget
import all ShallowSobolev.ScaledLeakage
import all ShallowSobolev.SharpRates
import all ShallowSobolev.ShellAssembly
import all ShallowSobolev.ShiftSelection
import all ShallowSobolev.Slices
import all ShallowSobolev.SlopeExpansion
import all ShallowSobolev.SlopeWeights
import all ShallowSobolev.SobolevUpper
import all ShallowSobolev.SphereProjection
import all ShallowSobolev.SphericalAverage
import all ShallowSobolev.Splines
import all ShallowSobolev.TargetChart
import all ShallowSobolev.TargetVariation
import all ShallowSobolev.TensorShear
import all ShallowSobolev.TiltedAverage
import all ShallowSobolev.TiltedEstimate
import all ShallowSobolev.TiltedParseval
import all ShallowSobolev.TiltedSpectrum
import all ShallowSobolev.TorusAverage
import all ShallowSobolev.TorusResponse
import all ShallowSobolev.Upper
import all ShallowSobolev.WeightedCarrier
import all ShallowSobolev.WindowSamples
import all ShallowSobolev.WindowScales

/-! Run `lake env lean Audit.lean` after building the library. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (modName, idx) in env.header.moduleNames.toList.zipIdx do
    if modName == `Solution || (`ShallowSobolev).isPrefixOf modName then
      unless env.header.imports.any (fun i => i.module == modName && i.importAll) do
        throwError "Audit needs 'import all {modName}' to check its private declarations"
      for decl in env.header.moduleData[idx]!.constNames do
        let extra := (← collectAxioms decl).filter fun ax ↦ !allowed.contains ax
        unless extra.isEmpty do
          throwError "{decl} depends on {extra}"
        count := count + 1
  if count == 0 then throwError "No library declarations were audited"
  logInfo m!"Checked the axiom dependencies of {count} library declarations."

#print axioms ShallowSobolev.sharpRates
#print axioms ShallowSobolev.critical_radial_lower
#print axioms ShallowSobolev.Palomar.sharpRates
#print axioms ShallowSobolev.Palomar.criticalRadialLower

#print axioms ShallowSobolev.criticalResponseTest
#print axioms ShallowSobolev.commonRadonTest
