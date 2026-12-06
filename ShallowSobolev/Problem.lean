module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Best shallow-network approximation on a Sobolev ball

The infimum in the restriction norm runs over whole-space extensions. We use extended
nonnegative reals so that a target with no Sobolev extension has infinite norm.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace

namespace ShallowSobolev

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def ballVolume (d : ℕ) : Measure (Space d) := volume.restrict (Metric.ball 0 1)

abbrev Target (d : ℕ) := Lp ℝ 2 (ballVolume d)
abbrev Extension (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

structure Neuron (d : ℕ) where
  coeff : ℝ
  weight : Space d
  bias : ℝ

abbrev Network (d n : ℕ) := Fin n → Neuron d

def Neuron.eval {d : ℕ} (u : Neuron d) (k : ℕ) (x : Space d) : ℝ :=
  u.coeff * max (⟪u.weight, x⟫_ℝ + u.bias) 0 ^ k

def Network.eval {d n : ℕ} (N : Network d n) (k : ℕ) (x : Space d) : ℝ :=
  ∑ i, (N i).eval k x

theorem Network.continuous_eval {d n : ℕ} (N : Network d n) (k : ℕ) :
    Continuous (N.eval k) := by
  unfold Network.eval Neuron.eval
  fun_prop

theorem memLp_ball {d : ℕ} {f : Space d → ℝ} (hf : Continuous f) (r : ℝ) :
    MemLp f 2 (volume.restrict (Metric.ball 0 r)) := by
  let μ : Measure (Space d) := volume.restrict (Metric.ball 0 r)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using
    (measure_ball_lt_top (μ := volume) (x := (0 : Space d)) (r := r))⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) r).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound (μ := μ) hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball] with x hx
  exact hM x (Metric.ball_subset_closedBall hx)

def Network.toLp {d n : ℕ} (N : Network d n) (k : ℕ) : Target d :=
  (memLp_ball (N.continuous_eval k) 1).toLp _

theorem Network.coeFn_toLp {d n : ℕ} (N : Network d n) (k : ℕ) :
    N.toLp k =ᵐ[ballVolume d] N.eval k := MemLp.coeFn_toLp _

theorem Network.toLp_append {d n m : ℕ} (F : Network d n) (G : Network d m) (k : ℕ) :
    Network.toLp (Fin.addCases F G : Network d (n + m)) k = F.toLp k + G.toLp k := by
  apply Lp.ext
  filter_upwards [Network.coeFn_toLp (Fin.addCases F G : Network d (n + m)) k,
    Lp.coeFn_add (F.toLp k) (G.toLp k), F.coeFn_toLp k, G.coeFn_toLp k] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, h₃, h₄]
  unfold Network.eval
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem Network.zero_toLp (d n k : ℕ) :
    Network.toLp (fun _ ↦ ⟨0, 0, 0⟩ : Network d n) k = 0 := by
  let Z : Network d n := fun _ ↦ ⟨0, 0, 0⟩
  apply Lp.ext
  filter_upwards [Z.coeFn_toLp k, (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ballVolume d))]
    with x hx hz
  change Z.toLp k x = (0 : Target d) x
  rw [hx, hz]
  simp [Z, Network.eval, Neuron.eval]

theorem Network.pad {d n m : ℕ} (F : Network d n) (h : n ≤ m) (k : ℕ) :
    ∃ G : Network d m, G.toLp k = F.toLp k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  let Z : Network d j := fun _ ↦ ⟨0, 0, 0⟩
  exact ⟨Fin.addCases F Z, by rw [Network.toLp_append, Network.zero_toLp, add_zero]⟩

theorem Network.sum {ι : Type*} {d : ℕ} (I : Finset ι) (w : ι → ℕ)
    (F : ∀ i, Network d (w i)) (k : ℕ) :
    ∃ G : Network d (∑ i ∈ I, w i), G.toLp k = ∑ i ∈ I, (F i).toLp k := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ ⟨0, 0, 0⟩, Network.zero_toLp d 0 k⟩
  | insert i I hi ih =>
    obtain ⟨G, hG⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨Fin.addCases (F i) G, by rw [Network.toLp_append, hG]⟩

def Network.scale {d n : ℕ} (N : Network d n) (r : ℝ) : Network d n :=
  fun j ↦ { N j with coeff := r * (N j).coeff }

theorem Network.eval_scale {d n : ℕ} (N : Network d n) (k : ℕ) (r : ℝ) (x : Space d) :
    (N.scale r).eval k x = r * N.eval k x := by
  simp only [Network.scale, Network.eval, Neuron.eval, Finset.mul_sum, mul_assoc]

theorem Network.toLp_scale {d n : ℕ} (N : Network d n) (k : ℕ) (r : ℝ) :
    (N.scale r).toLp k = r • N.toLp k := by
  apply Lp.ext
  filter_upwards [(N.scale r).coeFn_toLp k, Lp.coeFn_smul r (N.toLp k), N.coeFn_toLp k]
    with x hx hy hz
  simp only [hx, hy, Pi.smul_apply, hz, smul_eq_mul, Network.scale, Network.eval,
    Neuron.eval, Finset.mul_sum, mul_assoc]

/-- The Plancherel definition of the whole-space Bessel potential norm. -/
def globalNorm {d : ℕ} (s : ℝ) (F : Extension d) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Space d ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • (𝓕 F) ξ) 2 volume

theorem globalNorm_smul {d : ℕ} (s r : ℝ) (F : Extension d) :
    globalNorm s ((r : ℂ) • F) = ENNReal.ofReal |r| * globalNorm s F := by
  unfold globalNorm
  rw [fourier_smul]
  let weighted (x : Space d) := ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • (𝓕 F) x
  calc
    _ = eLpNorm ((r : ℂ) • weighted) 2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_smul (r : ℂ) (𝓕 F : Extension d)] with x hx
      simpa only [weighted, hx, Pi.smul_apply] using
        smul_comm ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) (r : ℂ) ((𝓕 F : Extension d) x)
    _ = _ := by simp [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, weighted]

def Extends {d : ℕ} (F : Extension d) (f : Target d) : Prop :=
  (∀ᵐ x ∂volume, (F x).im = 0) ∧ f =ᵐ[ballVolume d] fun x ↦ (F x).re

theorem Extends.smul {d : ℕ} {F : Extension d} {f : Target d} (h : Extends F f) (r : ℝ) :
    Extends ((r : ℂ) • F) (r • f) := by
  have hg := Lp.coeFn_smul (r : ℂ) F
  constructor
  · filter_upwards [hg, h.1] with x h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, Complex.mul_im]
    simp [h₂]
  · filter_upwards [ae_restrict_of_ae hg, Lp.coeFn_smul r f, h.2] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h₃, Complex.mul_re]
    simp

def restrictionNorm {d : ℕ} (s : ℝ) (f : Target d) : ℝ≥0∞ :=
  ⨅ (F : Extension d) (_ : Extends F f), globalNorm s F

def bestError {d : ℕ} (k n : ℕ) (f : Target d) : ℝ≥0∞ :=
  ⨅ N : Network d n, eLpNorm (fun x ↦ f x - N.eval k x) 2 (ballVolume d)

def worstError (d k : ℕ) (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (f : Target d) (_ : restrictionNorm s f ≤ 1), bestError k n f

theorem bestError_le_worstError {d k n : ℕ} {s : ℝ} {f : Target d} (hf : restrictionNorm s f ≤ 1) :
    bestError k n f ≤ worstError d k s n :=
  le_iSup₂ (f := fun (u : Target d) (_ : restrictionNorm s u ≤ 1) ↦ bestError k n u) f hf

theorem bestError_eq_iInf {d n : ℕ} (k : ℕ) (f : Target d) :
    bestError k n f = ⨅ N : Network d n, ENNReal.ofReal ‖f - N.toLp k‖ := by
  apply iInf_congr
  intro N
  rw [ofReal_norm, Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub f (N.toLp k), N.coeFn_toLp k] with x hx hy
  rw [hx, Pi.sub_apply, hy]

theorem bestError_le_norm {d k n : ℕ} (f : Target d) :
    bestError k n f ≤ eLpNorm f 2 (ballVolume d) := by
  let Z : Network d n := fun _ ↦ ⟨0, 0, 0⟩
  exact (iInf_le _ Z).trans_eq (by simp [Z, Network.eval, Neuron.eval])

theorem bestError_antitone {d : ℕ} (k : ℕ) (f : Target d) :
    Antitone (fun n ↦ bestError k n f) := by
  apply antitone_nat_of_succ_le
  intro n
  refine le_iInf fun N ↦ ?_
  let N' : Network d (n + 1) := Fin.cons ⟨0, 0, 0⟩ N
  exact (iInf_le _ N').trans_eq (by simp [N', Network.eval, Fin.sum_univ_succ, Neuron.eval])

theorem worstError_antitone (d k : ℕ) (s : ℝ) : Antitone (worstError d k s) := by
  intro n m h
  exact iSup₂_mono fun f _ ↦ bestError_antitone k f h

theorem norm_le_globalNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (F : Extension d) :
    eLpNorm F 2 volume ≤ globalNorm s F := by
  calc
    eLpNorm F 2 volume = eLpNorm (𝓕 F : Extension d) 2 volume := by
      simp only [← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]
    _ ≤ _ := eLpNorm_mono (Lp.aestronglyMeasurable _) fun ξ ↦ by
      have hw : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hw)]
      exact le_mul_of_one_le_left (norm_nonneg _) hw

theorem norm_le_restrictionNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (f : Target d) :
    eLpNorm f 2 (ballVolume d) ≤ restrictionNorm s f := by
  refine le_iInf₂ fun F hF ↦ ?_
  calc
    eLpNorm f 2 (ballVolume d) ≤ eLpNorm F 2 (ballVolume d) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hF.2.mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _)
    _ ≤ eLpNorm F 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := norm_le_globalNorm hs F

theorem worstError_le_one (d k n : ℕ) {s : ℝ} (hs : 0 ≤ s) : worstError d k s n ≤ 1 :=
  iSup₂_le fun f hf ↦ (bestError_le_norm f).trans ((norm_le_restrictionNorm hs f).trans hf)

/-- The three rates in Theorem 1, with natural logarithm and spline order `p = k + 1`. -/
def rate (d k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  let p := k + 1
  if s < (d : ℝ) * p then (n : ℝ) ^ (-s / d)
  else if s = (d : ℝ) * p then (Real.log (2 + n) / n) ^ p
  else ((n : ℝ) ^ p)⁻¹

/-- The two-sided uniform estimate asserted by Theorem 1 of the companion note. -/
def SharpRates : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → ∀ s : ℝ, 0 < s →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * rate d k s n) ≤ worstError d k s n ∧
      worstError d k s n ≤ ENNReal.ofReal (C * rate d k s n)

end ShallowSobolev
