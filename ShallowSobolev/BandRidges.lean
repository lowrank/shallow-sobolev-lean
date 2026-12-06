module

public import ShallowSobolev.RidgeSynthesis
public import ShallowSobolev.SlopeExpansion

/-! # Ridge decomposition of a multivariate Fourier band

The coordinate of largest frequency is written separately. Rearranging the Fourier
expansion on the grid of slopes gives one univariate trigonometric polynomial for
each lattice direction. Both the exact expansion and the weighted energy estimate
use the coefficients of the given band.
-/

@[expose] public noncomputable section

open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate

namespace ShallowSobolev

/-- Coefficient of longitudinal frequency `m` on direction `l`. -/
def gridCoefficient {h : ℕ} (R : ℝ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) (m : ℤ) (l : Fin h → ℤ) : ℂ :=
  ∑ ν ∈ N, slopeMatrix (4 * R / m) l ν * c m ν

/-- The univariate profile synthesized along one grid direction. -/
def gridProfile {h : ℕ} (R : ℝ) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) (l : Fin h → ℤ) : C(UnitAddCircle, ℂ) :=
  ∑ m ∈ M, gridCoefficient R N c m l • fourier m

private theorem mode_on_grid {h : ℕ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (hm : m ≠ 0) (hm' : |(m : ℝ)| ≤ 2 * R) (ν : Fin h → ℤ)
    {x : Fin h → ℝ} (hx : x ∈ transverseCube h) :
    HasSum (fun l : Fin h → ℤ ↦ slopeMatrix (4 * R / m) l ν * fourier m (gridOffset R l x))
      (mFourier ν (fun i ↦ (x i : UnitAddCircle))) := by
  let a (i : Fin h) := (4 * R / (m : ℝ)) * ν i
  let y (i : Fin h) := ((m : ℝ) / (4 * R)) * x i
  have hy (i : Fin h) : |y i| ≤ 1 / 4 := by
    have hi := hx i
    have hxi : |x i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    dsimp only [y]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * R)]
    have hquot : |(m : ℝ)| / (4 * R) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul hquot hxi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he (i : Fin h) : planeWave (a i) (y i) = fourier (ν i) (x i : UnitAddCircle) := by
    have hm₀ : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hh : a i * y i = (ν i : ℝ) * x i := by dsimp [a, y]; field_simp
    simp only [planeWave, fourier_coe_apply, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, div_one]
    congr 1
    have hhc := congrArg Complex.ofReal hh
    push_cast at hhc
    linear_combination 2 * Real.pi * Complex.I * hhc
  simpa only [slopeMatrix, fourier_gridOffset, a, y, ← he, mFourier, ContinuousMap.coe_mk] using
    tensor_slope_expansion a y hy

/-- Exact ridge expansion of every Fourier polynomial in the band, pointwise on
the cube. The longitudinal coordinate is measured on its quotient circle. -/
theorem band_grid_expansion {h : ℕ} {R : ℝ} (hR : 0 < R)
    (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ)
    (hm : ∀ m ∈ M, m ≠ 0 ∧ |(m : ℝ)| ≤ 2 * R)
    (t : UnitAddCircle) {x : Fin h → ℝ} (hx : x ∈ transverseCube h) :
    HasSum (fun l ↦ gridProfile R M N c l (t + gridOffset R l x))
      (∑ m ∈ M, ∑ ν ∈ N, c m ν * fourier m t * mFourier ν (fun i ↦ (x i : UnitAddCircle))) := by
  have H := hasSum_sum (fun m (hM : m ∈ M) ↦ hasSum_sum (fun ν (_ : ν ∈ N) ↦
    (mode_on_grid hR (hm m hM).1 (hm m hM).2 ν hx).mul_left (c m ν * fourier m t)))
  apply H.congr_fun
  intro l
  simp only [gridProfile, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    gridCoefficient, sum_mul, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro ν _
  ring

/-- The total energy of the ridge profiles with any prescribed polynomial weight.
The constant is uniform in the entire Fourier band. -/
theorem band_grid_energy (h u : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R →
    ∀ (M : Finset ℤ) (N : Finset (Fin h → ℤ)) (c : ℤ → (Fin h → ℤ) → ℂ),
    (∀ m ∈ M, R ≤ |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * R) →
    (∀ ν ∈ N, ∀ i, |(ν i : ℝ)| ≤ 2 * R) →
    Summable (fun l ↦ slopeWeight R l ^ (2 * u) *
      ∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
    (∑' l, slopeWeight R l ^ (2 * u) *
      ∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      C * ∑ m ∈ M, ∑ ν ∈ N, ‖c m ν‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := slope_analysis h u
  refine ⟨C, hC, fun R hR M N c hm hν ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  have hw (l : Fin h → ℤ) : 0 ≤ slopeWeight R l := prod_nonneg fun _ _ ↦ by positivity
  have hp (l : Fin h → ℤ) :
      (∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ m ∈ M, ‖gridCoefficient R N c m l‖ ^ 2 := by
    simpa only [gridProfile, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using
      integral_sq_fourier_sum (fourier (T := (1 : ℝ))) orthonormal_fourier M
        (fun m ↦ gridCoefficient R N c m l)
  have hb (L : Finset (Fin h → ℤ)) : (∑ l ∈ L, slopeWeight R l ^ (2 * u) *
      ∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        C * ∑ m ∈ M, ∑ ν ∈ N, ‖c m ν‖ ^ 2 := by
    simp_rw [hp]
    conv_lhs => simp only [mul_sum, pow_mul', ← mul_pow]
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro m hM
    obtain ⟨hm₁, hm₂⟩ := hm m hM
    have h₀ : 0 < |(m : ℝ)| := hR₀.trans_le hm₁
    have hd₁ : 1 ≤ |4 * R / (m : ℝ)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), le_div_iff₀ h₀]
      linarith
    have hd₂ : |4 * R / (m : ℝ)| ≤ 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * R), div_le_iff₀ h₀]
      linarith
    apply H R _ hR hd₁ L N _ (c m)
    intro ν hn i
    rw [abs_mul]
    nlinarith [mul_le_mul hd₂ (hν ν hn i) (abs_nonneg (ν i : ℝ)) (by norm_num : (0:ℝ) ≤ 4)]
  have hn (l : Fin h → ℤ) : 0 ≤ slopeWeight R l ^ (2 * u) *
      ∫ t, ‖gridProfile R M N c l t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    mul_nonneg (pow_nonneg (hw l) _) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩


/-- The sum of profile sup norms converges for every fixed finite Fourier band. -/
theorem gridProfile_summable_norm {h : ℕ} (R : ℝ) (M : Finset ℤ) (N : Finset (Fin h → ℤ))
    (c : ℤ → (Fin h → ℤ) → ℂ) : Summable fun l ↦ ‖gridProfile R M N c l‖ := by
  obtain ⟨B, _, hb⟩ := slopeKernel_lattice_bound 0
  have hK (r : ℝ) (ν : Fin h → ℤ) : Summable fun l ↦ ‖slopeMatrix r l ν‖ := by
    apply summable_of_sum_le (c := B ^ h) (fun _ ↦ norm_nonneg _)
    intro L
    simp only [slopeMatrix, norm_prod]
    apply sum_product_bound L (fun i z ↦ ‖slopeKernel ((z : ℝ) - r * ν i)‖)
      (fun _ _ ↦ norm_nonneg _)
    intro i T
    simpa only [one_mul, pow_zero] using hb (r * ν i) 1 (by norm_num) T
  let major (m : ℤ) (ν l : Fin h → ℤ) := ‖slopeMatrix (4 * R / m) l ν‖ * ‖c m ν‖
  have hs (m : ℤ) (ν : Fin h → ℤ) : Summable (major m ν) :=
    (hK _ ν).mul_right _
  have H := summable_sum (s := M) fun m _ ↦ summable_sum (s := N) fun ν _ ↦ hs m ν
  apply H.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro l
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro m _
  rw [norm_smul, fourier_norm, mul_one]
  exact (norm_sum_le ..).trans_eq (by simp [major])

end ShallowSobolev
