module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp approximation of Sobolev balls by shallow ReLU power networks

On the open Euclidean unit ball, how well can a sum of `n` neurons approximate the full
unit ball of the isotropic Sobolev space of order `s`? For activation degree `k ≥ 1` and
dimension `d ≥ 2`, the worst best-approximation error in L² has order `n^(-s/d)` below
`s = d(k+1)`, `(log(2+n)/n)^(k+1)` at equality, and `n^(-(k+1))` above it.
All inner and outer weights may depend on the target. At equality a radial polynomial,
chosen separately for each width, attains the lower bound up to a constant.

All quantities in the two statements are defined here using Mathlib. The two private
axioms mark the statements posed by the Challenge. The Solution provides their proofs.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev.Palomar

/-- The real Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Lebesgue measure restricted to the open unit ball. -/
def ballVolume (d : ℕ) : Measure (Space d) := volume.restrict (Metric.ball 0 1)

/-- Real L² functions on the ball, identified almost everywhere. -/
abbrev Target (d : ℕ) := Lp ℝ 2 (ballVolume d)

/-- Whole-space L² functions in the complex Fourier representation. -/
abbrev Extension (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

/-- A single neuron with unrestricted outer coefficient, input weight, and bias. -/
structure Neuron (d : ℕ) where
  coeff : ℝ
  weight : Space d
  bias : ℝ

/-- A width-`n` network, with zero coefficients permitted. -/
abbrev Network (d n : ℕ) := Fin n → Neuron d

/-- The degree-`k` truncated-power ridge evaluated at `x`. -/
def Neuron.eval {d : ℕ} (u : Neuron d) (k : ℕ) (x : Space d) : ℝ :=
  u.coeff * max (⟪u.weight, x⟫_ℝ + u.bias) 0 ^ k

/-- The sum of the outputs of all neurons. -/
def Network.eval {d n : ℕ} (N : Network d n) (k : ℕ) (x : Space d) : ℝ :=
  ∑ i, (N i).eval k x

/-- The whole-space Sobolev norm with Fourier weight `(1 + ‖ξ‖²)^(s/2)`. -/
def globalNorm {d : ℕ} (s : ℝ) (F : Extension d) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Space d ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (𝓕 F) ξ) 2 volume

/-- The extension is real almost everywhere and agrees with the target on the ball. -/
def Extends {d : ℕ} (F : Extension d) (f : Target d) : Prop :=
  (∀ᵐ x ∂volume, (F x).im = 0) ∧ f =ᵐ[ballVolume d] fun x ↦ (F x).re

/-- The infimum of the whole-space Sobolev norms of all extensions. -/
def restrictionNorm {d : ℕ} (s : ℝ) (f : Target d) : ℝ≥0∞ :=
  ⨅ (F : Extension d) (_ : Extends F f), globalNorm s F

/-- Best L² approximation of a given target over all width-`n` networks. -/
def bestError {d : ℕ} (k n : ℕ) (f : Target d) : ℝ≥0∞ :=
  ⨅ N : Network d n, eLpNorm (fun x ↦ f x - N.eval k x) 2 (ballVolume d)

/-- The worst best-approximation error on the restriction Sobolev unit ball. -/
def worstError (d k : ℕ) (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (f : Target d) (_ : restrictionNorm s f ≤ 1), bestError k n f

/-- The three rates for smoothness below, at, and above the spline threshold. -/
def rate (d k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  let p := k + 1
  if s < (d : ℝ) * p then (n : ℝ) ^ (-s / d)
  else if s = (d : ℝ) * p then (Real.log (2 + n) / n) ^ p
  else ((n : ℝ) ^ p)⁻¹

/-- The two comparison constants may depend on dimension, degree and smoothness. -/
def SharpRates : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → ∀ s : ℝ, 0 < s →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * rate d k s n) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C * rate d k s n)

/-- The target agrees almost everywhere with a real polynomial in the squared radius. -/
def IsRadialPolynomial {d : ℕ} (f : Target d) : Prop :=
  ∃ P : Polynomial ℝ, f =ᵐ[ballVolume d] fun x ↦ P.eval (‖x‖ ^ 2)

private axiom ratesStatement : SharpRates

private axiom radialStatement {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∃ f : Target d,
      IsRadialPolynomial f ∧ restrictionNorm ((d : ℝ) * (k + 1 : ℕ)) f ≤ 1 ∧
      ENNReal.ofReal (b * (Real.log (2 + n) / n) ^ (k + 1)) ≤ bestError k n f

/-- The sharp two-sided estimate for every positive smoothness and every positive width. -/
theorem sharpRates : SharpRates := ratesStatement

/-- At critical smoothness, a radial polynomial witnesses the logarithmic lower bound. -/
theorem criticalRadialLower {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∃ f : Target d,
      IsRadialPolynomial f ∧ restrictionNorm ((d : ℝ) * (k + 1 : ℕ)) f ≤ 1 ∧
      ENNReal.ofReal (b * (Real.log (2 + n) / n) ^ (k + 1)) ≤ bestError k n f :=
  radialStatement hd hk

end ShallowSobolev.Palomar
