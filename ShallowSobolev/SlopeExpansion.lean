module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Expansion on the grid of slopes

A smooth cutoff localizes a real-frequency exponential to the middle of a period.
Poisson summation gives its coefficients on the integer grid, including for a
noninteger original frequency. The same Schwartz function controls every translate.
-/

@[expose] public noncomputable section

open FourierTransform Finset
open scoped SchwartzMap ContDiff

namespace ShallowSobolev

def slopeBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- An exponential with frequency measured in cycles per unit length. -/
def planeWave (a y : ℝ) : ℂ := Complex.exp ((2 * Real.pi * a * y : ℝ) * Complex.I)

def windowedWave (a : ℝ) : 𝓢(ℝ, ℂ) :=
  let f (x : ℝ) := (slopeBump x : ℂ) * planeWave a x
  have hc : HasCompactSupport f :=
    (slopeBump.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).mul_right
  have hs : ContDiff ℝ ∞ f := by
    apply (Complex.ofRealCLM.contDiff.comp slopeBump.contDiff).mul
    unfold planeWave
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  hc.toSchwartzMap hs

/-- Fourier transform of the cutoff before modulation. -/
def slopeKernel : 𝓢(ℝ, ℂ) := 𝓕 (windowedWave 0)

private theorem windowedWave_fourier (a b : ℝ) :
    𝓕 (windowedWave a) b = slopeKernel (b - a) := by
  change (𝓕 (windowedWave a) : 𝓢(ℝ, ℂ)) b = (𝓕 (windowedWave 0) : 𝓢(ℝ, ℂ)) (b - a)
  simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  refine .of_forall fun x ↦ ?_
  change Complex.exp _ * ((slopeBump x : ℂ) * planeWave a x) =
    Complex.exp _ * ((slopeBump x : ℂ) * planeWave 0 x)
  simp only [planeWave, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [mul_left_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  ring

/-- Uniform rapid decay of the slope kernel on the whole real line. -/
theorem slopeKernel_decay (u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 + |x|) ^ u * ‖slopeKernel x‖ ≤ C := by
  let C := 2 ^ u * (Finset.Iic (u, 0)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) slopeKernel
  have h (x : ℝ) : (1 + |x|) ^ u * ‖slopeKernel x‖ ≤ C := by
    simpa only [C, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (u, 0))
        (k := u) (n := 0) le_rfl le_rfl slopeKernel x
  have h₀ := h 0
  refine ⟨C + 1, ?_, fun x ↦ (h x).trans (by linarith)⟩
  simp only [abs_zero, add_zero, one_pow, one_mul] at h₀
  linarith [norm_nonneg (slopeKernel 0)]

/-- Reconstruction of a fractional Fourier mode inside the central half-period. -/
theorem planeWave_slope_expansion (a : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 4) :
    (∑' l : ℤ, slopeKernel (l - a) * fourier l (y : UnitAddCircle)) = planeWave a y := by
  have h := (windowedWave a).tsum_eq_tsum_fourier y
  simp_rw [windowedWave_fourier] at h
  rw [← h, tsum_eq_single 0]
  · have hb : slopeBump y = 1 :=
      slopeBump.one_of_mem_closedBall (by simpa [slopeBump, Metric.mem_closedBall] using hy)
    change (slopeBump (y + (0 : ℤ)) : ℂ) * planeWave a (y + (0 : ℤ)) = _
    simp [hb]
  · intro l hl
    have hl₁ : (1 : ℝ) ≤ |(l : ℝ)| := by
      exact_mod_cast (show 1 ≤ |l| from Int.one_le_abs hl)
    have hd : 1 / 2 ≤ |y + (l : ℝ)| := by
      have hh := abs_sub (y + (l : ℝ)) y
      rw [add_sub_cancel_left] at hh
      linarith
    have hb := slopeBump.zero_of_le_dist (x := y + (l : ℝ))
      (by simpa [slopeBump] using hd)
    change (slopeBump _ : ℂ) * _ = 0
    rw [hb]
    simp


private def latticeTail (z : ℤ) : ℝ := ((1 + |(z : ℝ)|) ^ 2)⁻¹

private theorem latticeTail_summable : Summable latticeTail := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [latticeTail, add_comm] using hs

private def decayWeight (u : ℕ) (x : ℝ) := (1 + |x|) ^ u * ‖slopeKernel x‖

private theorem decayWeight_nonneg (u : ℕ) (x : ℝ) : 0 ≤ decayWeight u x := by
  unfold decayWeight
  positivity

/-- A translated arithmetic progression with spacing at least one samples the
rapidly decreasing kernel with a uniform weighted row sum. -/
theorem slopeKernel_lattice_bound (u : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a r : ℝ), 1 ≤ |r| → ∀ S : Finset ℤ,
      ∑ z ∈ S, (1 + |r * z - a|) ^ u * ‖slopeKernel (r * z - a)‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := slopeKernel_decay (u + 2)
  have hT : 0 ≤ ∑' z, latticeTail z := tsum_nonneg fun z ↦ by dsimp [latticeTail]; positivity
  refine ⟨4 * C * (1 + ∑' z, latticeTail z), by positivity, fun a r hr S ↦ ?_⟩
  have hr₀ : r ≠ 0 := abs_pos.mp (by linarith : 0 < |r|)
  let q := ⌊a / r⌋
  have hf₁ : (q : ℝ) ≤ a / r := Int.floor_le _
  have hf₂ : a / r < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hd (z : ℤ) : 1 + |((z - q : ℤ) : ℝ)| ≤ 2 * (1 + |r * z - a|) := by
    have he : (z : ℝ) - a / r = (r * z - a) / r := by field_simp
    have hdist : |(z : ℝ) - a / r| ≤ |r * z - a| := by
      rw [he, abs_div]
      exact div_le_self (abs_nonneg _) hr
    have h := abs_sub_le (z : ℝ) (a / r) (q : ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hf₁)] at h
    push_cast
    linarith [abs_nonneg (r * z - a)]
  have hpoint (z : ℤ) : decayWeight u (r * z - a) ≤ 4 * C * latticeTail (z - q) := by
    let x := r * z - a
    let v := 1 + |((z - q : ℤ) : ℝ)|
    have hv : 0 < v := by dsimp [v]; positivity
    have hx : 0 ≤ decayWeight u x := decayWeight_nonneg _ _
    have hv' : v ^ 2 ≤ (2 * (1 + |x|)) ^ 2 := pow_le_pow_left₀ hv.le (hd z) _
    change decayWeight u x ≤ 4 * C * (v ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hv _)]
    calc
      _ ≤ decayWeight u x * (2 * (1 + |x|)) ^ 2 := mul_le_mul_of_nonneg_left hv' hx
      _ = 4 * ((1 + |x|) ^ (u + 2) * ‖slopeKernel x‖) := by
        unfold decayWeight
        rw [pow_add]
        ring
      _ ≤ _ := by gcongr; exact hc x
  have hinj : Function.Injective (fun z : ℤ ↦ z - q) := fun _ _ h ↦ sub_left_inj.mp h
  have hsum := latticeTail_summable.sum_le_tsum (S.image fun z ↦ z - q)
    (fun z _ ↦ by dsimp [latticeTail]; positivity)
  rw [sum_image hinj.injOn] at hsum
  calc
    _ ≤ ∑ z ∈ S, 4 * C * latticeTail (z - q) := sum_le_sum fun z _ ↦ hpoint z
    _ = 4 * C * ∑ z ∈ S, latticeTail (z - q) := (mul_sum ..).symm
    _ ≤ _ := by gcongr; linarith

/-- The multidimensional cutoff kernel is the tensor product of the one-dimensional
cutoffs. Its Fourier expansion uses integer directions even for fractional centers. -/
def slopeMatrix {h : ℕ} (r : ℝ) (l ν : Fin h → ℤ) : ℂ :=
  ∏ i, slopeKernel ((l i : ℝ) - r * ν i)

def slopeWeight {h : ℕ} (R : ℝ) (l : Fin h → ℤ) : ℝ :=
  ∏ i, (1 + |(l i : ℝ)| / R)

theorem sum_product_bound {h : ℕ} (S : Finset (Fin h → ℤ))
    (f : Fin h → ℤ → ℝ) (hn : ∀ i z, 0 ≤ f i z) {B : ℝ}
    (hb : ∀ i (T : Finset ℤ), ∑ z ∈ T, f i z ≤ B) :
    ∑ v ∈ S, ∏ i, f i (v i) ≤ B ^ h := by
  classical
  let T (i : Fin h) := S.image (fun v ↦ v i)
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset T, ∏ i, f i (v i) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun v hv ↦ Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem _ hv
      · exact fun v _ _ ↦ prod_nonneg fun i _ ↦ hn i _
    _ = ∏ i, ∑ z ∈ T i, f i z := (prod_univ_sum ..).symm
    _ ≤ ∏ _ : Fin h, B :=
      Finset.prod_le_prod₀ (fun i _ ↦ sum_nonneg fun z _ ↦ hn i z) (fun i _ ↦ hb _ _)
    _ = _ := by simp

private theorem weighted_entry {h : ℕ} {R r : ℝ} (hR : 1 ≤ R) (u : ℕ)
    (l ν : Fin h → ℤ) (hν : ∀ i, |r * ν i| ≤ 8 * R) :
    slopeWeight R l ^ u * ‖slopeMatrix r l ν‖ ≤
      (9 ^ u) ^ h * ∏ i, decayWeight u ((l i : ℝ) - r * ν i) := by
  have hR₀ : 0 < R := by linarith
  have hw (i : Fin h) : 1 + |(l i : ℝ)| / R ≤ 9 * (1 + |(l i : ℝ) - r * ν i|) := by
    have ha := abs_sub_le (l i : ℝ) (r * ν i) 0
    simp only [sub_zero] at ha
    have hdiv := div_le_div_of_nonneg_right (ha.trans (add_le_add_right (hν i) _)) hR₀.le
    rw [add_div, mul_div_cancel_right₀ _ hR₀.ne'] at hdiv
    linarith [div_le_self (abs_nonneg ((l i : ℝ) - r * ν i)) hR,
      abs_nonneg ((l i : ℝ) - r * ν i)]
  simp only [slopeWeight, slopeMatrix, norm_prod, ← prod_pow, ← prod_mul_distrib]
  calc
    _ ≤ ∏ i, ((9 : ℝ) ^ u * decayWeight u ((l i : ℝ) - r * ν i)) := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
      intro i _
      rw [decayWeight, ← mul_assoc, ← mul_pow]
      gcongr
      exact hw i
    _ = _ := by simp [prod_mul_distrib]

/-- Finite rectangular Schur test with absolute row and column sums. -/
private theorem matrix_energy {ι κ : Type*} (I : Finset ι) (J : Finset κ) (K : ι → κ → ℂ)
    (c : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ I, ∑ j ∈ J, ‖K i j‖ ≤ B) (hcol : ∀ j ∈ J, ∑ i ∈ I, ‖K i j‖ ≤ B) :
    ∑ i ∈ I, ‖∑ j ∈ J, K i j * c j‖ ^ 2 ≤ B ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  have hpoint (i) (hi : i ∈ I) : ‖∑ j ∈ J, K i j * c j‖ ^ 2 ≤
      B * ∑ j ∈ J, ‖K i j‖ * ‖c j‖ ^ 2 := by
    calc
      _ ≤ (∑ j ∈ J, ‖K i j * c j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
      _ ≤ (∑ j ∈ J, ‖K i j‖) * ∑ j ∈ J, ‖K i j‖ * ‖c j‖ ^ 2 := by
        apply sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ by positivity)
        intro j _
        rw [norm_mul]
        ring_nf
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i hi) (sum_nonneg fun _ _ ↦ by positivity)
  calc
    _ ≤ ∑ i ∈ I, B * ∑ j ∈ J, ‖K i j‖ * ‖c j‖ ^ 2 := sum_le_sum hpoint
    _ = B * ∑ j ∈ J, (∑ i ∈ I, ‖K i j‖) * ‖c j‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ B * ∑ j ∈ J, B * ‖c j‖ ^ 2 := by
      gcongr with j hj
      exact hcol j hj
    _ = _ := by rw [← mul_sum, sq, mul_assoc]

/-- The weighted square-sum estimate for one frequency slice, uniform in the
bandwidth, both finite index sets, and the dilated lattice spacing. -/
theorem slope_analysis (h u : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R r : ℝ), 1 ≤ R → 1 ≤ |r| →
    ∀ (L N : Finset (Fin h → ℤ)), (∀ ν ∈ N, ∀ i, |r * ν i| ≤ 8 * R) →
      ∀ c : (Fin h → ℤ) → ℂ,
        ∑ l ∈ L, (slopeWeight R l ^ u * ‖∑ ν ∈ N, slopeMatrix r l ν * c ν‖) ^ 2 ≤
          C * ∑ ν ∈ N, ‖c ν‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := slopeKernel_lattice_bound u
  let K : ℝ := (9 ^ u) ^ h * B ^ h
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2, by positivity, fun R r hR hr L N hν c ↦ ?_⟩
  let A (l ν : Fin h → ℤ) : ℂ := (slopeWeight R l ^ u : ℝ) * slopeMatrix r l ν
  have hw (l : Fin h → ℤ) : 0 ≤ slopeWeight R l := by
    apply prod_nonneg
    intro i _
    have : 0 ≤ R := by linarith
    positivity
  have he (l ν : Fin h → ℤ) :
      ‖A l ν‖ = slopeWeight R l ^ u * ‖slopeMatrix r l ν‖ := by simp [A, abs_of_nonneg (hw l)]
  have hrow (l : Fin h → ℤ) (_ : l ∈ L) : ∑ ν ∈ N, ‖A l ν‖ ≤ K := by
    simp_rw [he]
    apply (sum_le_sum fun ν hν' ↦ weighted_entry hR u l ν (hν ν hν')).trans
    rw [← mul_sum]
    dsimp only [K]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_product_bound N (fun i z ↦ decayWeight u ((l i : ℝ) - r * z))
      (fun i z ↦ decayWeight_nonneg _ _) ?_
    intro i T
    simpa only [decayWeight, neg_mul, sub_eq_add_neg, neg_neg, add_comm] using
      hb (-(l i : ℝ)) (-r) (by simpa using hr) T
  have hcol (ν : Fin h → ℤ) (hν' : ν ∈ N) : ∑ l ∈ L, ‖A l ν‖ ≤ K := by
    simp_rw [he]
    apply (sum_le_sum fun l _ ↦ weighted_entry hR u l ν (hν ν hν')).trans
    rw [← mul_sum]
    dsimp only [K]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_product_bound L (fun i z ↦ decayWeight u ((z : ℝ) - r * ν i))
      (fun i z ↦ decayWeight_nonneg _ _) ?_
    intro i T
    simpa only [decayWeight, one_mul] using hb (r * ν i) 1 (by norm_num) T
  have H := matrix_energy L N A c hK.le hrow hcol
  simpa only [A, mul_assoc, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (hw _) _)] using H


private theorem tensor_hasSum (h : ℕ) (v : Fin h → ℤ → ℂ) (m : Fin h → ℂ)
    (hs : ∀ i, HasSum (v i) (m i)) (hn : ∀ i, Summable fun z ↦ ‖v i z‖) :
    HasSum (fun l : Fin h → ℤ ↦ ∏ i, v i (l i)) (∏ i, m i) ∧
      Summable (fun l : Fin h → ℤ ↦ ‖∏ i, v i (l i)‖) := by
  induction h with
  | zero =>
    exact ⟨by simp, .of_finite⟩
  | succ h ih =>
    obtain ⟨H, Hn⟩ := ih (fun i ↦ v i.succ) (fun i ↦ m i.succ) (fun i ↦ hs i.succ)
      (fun i ↦ hn i.succ)
    let e := Fin.consEquiv (n := h) (fun _ ↦ ℤ)
    let w (l : Fin h → ℤ) := ∏ i, v i.succ (l i)
    have Hpn := Summable.mul_norm (f := v 0) (g := w) (hn 0) Hn
    have Hp := HasSum.mul (f := v 0) (g := w) (hs 0) H Hpn.of_norm
    constructor
    · apply e.hasSum_iff.mp
      simpa only [Function.comp_def, w, e, Fin.prod_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ] using Hp
    · apply e.summable_iff.mp
      simpa only [Function.comp_def, w, e, Fin.prod_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ] using Hpn

/-- Absolute convergence and reconstruction for an arbitrary transverse dimension. -/
theorem tensor_slope_expansion {h : ℕ} (a y : Fin h → ℝ) (hy : ∀ i, |y i| ≤ 1 / 4) :
    HasSum (fun l : Fin h → ℤ ↦ (∏ i, slopeKernel ((l i : ℝ) - a i)) *
      UnitAddTorus.mFourier l (fun i ↦ (y i : UnitAddCircle))) (∏ i, planeWave (a i) (y i)) := by
  obtain ⟨B, _, hb⟩ := slopeKernel_lattice_bound 0
  let v (i : Fin h) (z : ℤ) := slopeKernel ((z : ℝ) - a i) * fourier z (y i : UnitAddCircle)
  have hn (i : Fin h) : Summable fun z ↦ ‖v i z‖ := by
    apply summable_of_sum_le (c := B) (fun _ ↦ norm_nonneg _)
    intro T
    simpa only [v, norm_mul, fourier_apply, Circle.norm_coe, mul_one, one_mul, pow_zero] using
      hb (a i) 1 (by norm_num) T
  have hs (i : Fin h) : HasSum (v i) (planeWave (a i) (y i)) := by
    rw [← planeWave_slope_expansion (a i) (hy i)]
    exact (hn i).of_norm.hasSum
  simpa only [v, UnitAddTorus.mFourier, ContinuousMap.coe_mk, prod_mul_distrib] using
    (tensor_hasSum h v _ hs hn).1

end ShallowSobolev
