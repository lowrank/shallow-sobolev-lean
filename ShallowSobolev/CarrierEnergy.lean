module

public import ShallowSobolev.OffsetFourier
public import ShallowSobolev.WeightedCarrier
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Lower energy of the target carrier

A low moment makes the weighted mean square of the carrier exactly half the
mass of the window. Integration by parts against sin(qθ) gives a lower bound
for its first derivative, with no loss at either endpoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Polynomial FourierTransform

namespace ShallowSobolev

private theorem cosine_change {F : ℝ → ℝ} (hf : Continuous F) :
    (∫ t in (0 : ℝ)..π, F (cos t) * sin t) = ∫ b in (-1 : ℝ)..1, F b := by
  have he := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π)
    (fun t _ ↦ Real.hasDerivAt_cos t) continuous_sin.neg.continuousOn hf
  rw [cos_zero, cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at he
  simpa only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] using he

private theorem carrier_reg {N L : ℕ} (h : (N:ℝ) < L + 1/2) (q : ℕ) :
    ContDiff ℝ N (offsetCarrier L q) := by
  rw [offsetCarrier_eq_weightedOffset]
  exact ((contDiff_positivePower _ h).comp (contDiff_const.sub (contDiff_id.pow 2))).mul
    (by exact_mod_cast (Polynomial.Chebyshev.T ℝ (q : ℤ)).contDiff_aeval N)

private theorem carrier_compact (L q : ℕ) : HasCompactSupport (offsetCarrier L q) := by
  rw [offsetCarrier_eq_weightedOffset]
  exact compact_weightedOffset (by positivity) _

private theorem window_interval {L : ℕ} :
    (∫ b in (-1 : ℝ)..1, offsetCarrier L 0 b) = ∫ b, offsetCarrier L 0 b := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro b hb
  apply offsetCarrier_zero
  rcases le_or_gt b (-1) with h | h
  · exact (show 1 ≤ -b by linarith).trans (neg_le_abs b)
  · exact (le_of_not_ge fun he ↦ hb ⟨h, he⟩).trans (le_abs_self b)

def windowMass (L : ℕ) := ∫ b : ℝ, offsetCarrier L 0 b

theorem windowMass_pos (L : ℕ) : 0 < windowMass L := by
  apply (offsetCarrier_continuous L 0).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 0) (carrier_compact L 0)
  · intro b; simp [offsetCarrier]
  · simp [offsetCarrier]

private theorem carrier_overlap (L q : ℕ) (hq : L+1 < q) :
    windowMass L / 2 ≤ ∫ t in (0 : ℝ)..π, offsetCarrier L q (cos t) * cos (q*t) := by
  let f := offsetCarrier L q
  let g (b : ℝ) := f b * cos (q * arccos b)
  have hg : Continuous g := (offsetCarrier_continuous L q).mul (by fun_prop)
  have he (b : ℝ) : g b = (offsetCarrier L 0 b + offsetCarrier L (2*q) b) / 2 := by
    simp only [g, f, offsetCarrier, Nat.cast_zero, zero_mul, cos_zero, mul_one,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc, Real.cos_two_mul]
    ring
  have hm := offsetCarrier_moment 0 L (2*q) (Or.inl (by omega))
  simp only [pow_zero, one_mul] at hm
  have hmass : (∫ b in (-1 : ℝ)..1, g b) = windowMass L / 2 := by
    simp only [he, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add ((offsetCarrier_continuous L 0).intervalIntegrable ..)
      ((offsetCarrier_continuous L (2*q)).intervalIntegrable ..), hm, add_zero, window_interval, windowMass]
  rw [← hmass, ← cosine_change hg]
  apply intervalIntegral.integral_mono_on pi_pos.le (((hg.comp continuous_cos).mul continuous_sin).intervalIntegrable ..)
    (((offsetCarrier_continuous L q).comp continuous_cos).mul (by fun_prop) |>.intervalIntegrable ..)
  intro t ht
  have hc := Real.arccos_cos ht.1 ht.2
  change (f (cos t) * cos (q*arccos (cos t))) * sin t ≤ f (cos t) * cos (q*t)
  rw [hc]
  apply mul_le_of_le_one_right _ (sin_le_one _)
  simp only [f, offsetCarrier, hc, mul_assoc, ← sq]
  positivity

/-- The offset derivative of every sufficiently high carrier has squared L²
norm at least q² times a positive constant depending only on the window. -/
theorem carrier_derivative_lower {L q : ℕ} (hL : 1 ≤ L) (hq : L+1 < q) :
    (windowMass L / 2 * q)^2 / 2 ≤ ∫ b, (deriv (offsetCarrier L q) b)^2 := by
  let f := offsetCarrier L q
  let A (t : ℝ) := deriv f (cos t)
  let S (t : ℝ) := sin (q*t)
  let C (t : ℝ) := cos (q*t)
  have hr : ContDiff ℝ 1 f := carrier_reg (by exact_mod_cast (show (1:ℝ) < L + 1/2 by
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith)) q
  have hA : Continuous A := hr.continuous_deriv le_rfl |>.comp continuous_cos
  have hS : Continuous S := by unfold S; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hcF : Continuous (fun t ↦ f (cos t)) := hr.continuous.comp continuous_cos
  have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := π)
    (u := fun t ↦ f (cos t)) (v := S) (u' := fun t ↦ A t * -sin t) (v' := fun t ↦ C t * q)
    (fun t _ ↦ ((hr.differentiable one_ne_zero _).hasDerivAt.comp t (Real.hasDerivAt_cos t)))
    (fun t _ ↦ by simpa only [S, C, Function.comp_def, id_eq, mul_one] using!
      (Real.hasDerivAt_sin ((q:ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (q:ℝ)))
    ((hA.mul continuous_sin.neg).intervalIntegrable ..) ((hC.mul continuous_const).intervalIntegrable ..)
  have hident : (∫ t in (0 : ℝ)..π, A t * S t * sin t) =
      (q:ℝ) * ∫ t in (0 : ℝ)..π, f (cos t) * C t := by
    have he (t : ℝ) : A t * -sin t * S t = -(A t*S t*sin t) := by ring
    have hv (t : ℝ) : f (cos t) * (C t*q) = (q:ℝ) * (f (cos t) * C t) := by ring
    simpa only [he, hv, S, Real.sin_nat_mul_pi, mul_zero, sin_zero, sub_zero, zero_sub, neg_neg,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] using hpart.symm
  let c₀ := windowMass L / 2 * q / 2
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; have := windowMass_pos L; positivity
  have hquant : 2 * c₀ * ((q:ℝ) * (windowMass L / 2)) ≤
      (∫ b in (-1:ℝ)..1, (deriv f b)^2) + c₀^2 * 2 := by
    calc
      _ ≤ (2*c₀) * ((q:ℝ) * ∫ t in (0:ℝ)..π, f (cos t)*C t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (carrier_overlap L q hq) (Nat.cast_nonneg _)) (by positivity)
      _ = ∫ t in (0:ℝ)..π, (2*c₀)*(A t*S t*sin t) := by rw [intervalIntegral.integral_const_mul, hident]
      _ ≤ ∫ t in (0:ℝ)..π, A t ^ 2 * sin t + c₀^2 * sin t := by
        apply intervalIntegral.integral_mono_on pi_pos.le
          ((continuous_const.mul ((hA.mul hS).mul continuous_sin)).intervalIntegrable ..)
          (((hA.pow 2).mul continuous_sin |>.add (continuous_const.mul continuous_sin)).intervalIntegrable ..)
        intro t ht
        have hb : S t^2 ≤ 1 := by dsimp [S]; nlinarith [sin_sq_add_cos_sq ((q:ℝ)*t), sq_nonneg (cos ((q:ℝ)*t))]
        have ht' := mul_le_mul_of_nonneg_right (show 2*c₀*(A t*S t) ≤ A t^2+c₀^2 by
          nlinarith only [sq_nonneg (A t - c₀*S t), mul_le_mul_of_nonneg_left hb (sq_nonneg c₀)])
          (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
        change (2*c₀)*(A t*S t*sin t) ≤ A t^2 * sin t + c₀^2 * sin t
        linarith only [ht']
      _ = _ := by
        rw [intervalIntegral.integral_add (f := fun t ↦ A t^2 * sin t) (g := fun t ↦ c₀^2 * sin t)
          (((hA.pow 2).mul continuous_sin).intervalIntegrable ..) ((continuous_const.mul continuous_sin).intervalIntegrable ..),
          intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
        rw [show (∫ t in (0:ℝ)..π, A t ^ 2 * sin t) = _ from cosine_change ((hr.continuous_deriv le_rfl).pow 2)]
        simp only [Pi.pow_apply]
        ring
  have hk : HasCompactSupport (deriv f) := (carrier_compact L q).deriv
  have hm : MemLp (deriv f) 2 volume := (hr.continuous_deriv le_rfl).memLp_of_hasCompactSupport hk
  have hsub : (∫ b in (-1:ℝ)..1, (deriv f b)^2) ≤ ∫ b, (deriv f b)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_le_integral hm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  dsimp only [c₀] at hquant
  change _ ≤ ∫ b, (deriv f b)^2
  linarith only [hquant, hsub]


private theorem carrier_energy_le (L q : ℕ) : (∫ b : ℝ, (offsetCarrier L q b)^2) ≤ 2 := by
  have hs : (∫ b, (offsetCarrier L q b)^2) = ∫ b in Ioc (-1 : ℝ) 1, (offsetCarrier L q b)^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro b hb
    rw [offsetCarrier_zero (by
      rcases le_or_gt b (-1) with h | h
      · exact (show 1 ≤ -b by linarith).trans (neg_le_abs b)
      · exact (le_of_not_ge fun he ↦ hb ⟨h, he⟩).trans (le_abs_self b))]
    norm_num
  rw [hs, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  calc
    _ ≤ ∫ b in (-1:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (((offsetCarrier_continuous L q).pow 2).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..)
      intro b _
      change (Real.sqrt (1-b^2) ^ (2*L+1) * cos (q*arccos b))^2 ≤ 1
      have hh : Real.sqrt (1-b^2) ≤ 1 := (Real.sqrt_le_one).mpr (by linarith [sq_nonneg b])
      rw [mul_pow]
      apply (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hh))).trans
      nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*arccos b), sq_nonneg (sin ((q:ℝ)*arccos b))]
    _ = _ := by simp; norm_num

private theorem moments_upgrade (M : ℕ) (hM : 2 ≤ M) {a r q : ℝ} (hr : 0 < r)
    (hr' : r^2 = a/4) (hq : 0 < q) {W : ℝ → ℝ} (hn : ∀ x, 0 ≤ W x) (hWi : Integrable W)
    (h₂i : Integrable fun x ↦ |x|^2 * W x) (hMi : Integrable fun x ↦ |x|^M * W x)
    (hW : (∫ x, W x) ≤ 2) (h₂ : a*q^2 ≤ ∫ x, |x|^2 * W x) :
    (a/2*r^(M-2))*q^M ≤ ∫ x, |x|^M * W x := by
  let t := r*q
  have ht : 0 < t := mul_pos hr hq
  have he : M = (M-2)+2 := by omega
  have hbound (x : ℝ) : t^(M-2) * (|x|^2*W x) ≤ t^M * W x + |x|^M * W x := by
    have hb : t^(M-2) * |x|^2 ≤ t^M + |x|^M := by
      by_cases hx : |x| ≤ t
      · calc
          _ ≤ t^(M-2)*t^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
          _ = t^M := by rw [← pow_add, ← he]
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · calc
          _ ≤ |x|^(M-2)*|x|^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (le_of_not_ge hx) _) (sq_nonneg _)
          _ = |x|^M := by rw [← pow_add, ← he]
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hb (hn x)
  have hv := integral_mono (h₂i.const_mul (t^(M-2))) ((hWi.const_mul (t^M)).add hMi) hbound
  simp only [Pi.add_apply] at hv
  rw [integral_const_mul, integral_add (hWi.const_mul _) hMi, integral_const_mul] at hv
  have h₁ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht.le (M-2))
  have h₀ := mul_le_mul_of_nonneg_left hW (pow_nonneg ht.le M)
  have htM : t^M = t^(M-2)*t^2 := by rw [← pow_add, ← he]
  have ht' : t^2 = a/4*q^2 := by dsimp [t]; rw [mul_pow, hr']
  have hqM : q^M = q^(M-2)*q^2 := by rw [← pow_add, ← he]
  rw [htM, ht'] at h₀ hv
  rw [hqM]
  dsimp only [t] at h₁ h₀ hv
  rw [mul_pow] at h₁ h₀ hv
  linarith only [h₀, h₁, hv]

/-- Lower bound on the positive-ray Fourier moment of a single carrier, uniform
in its frequency. The exponent M = 2p + d - 1 is the one needed for the ball test. -/
theorem carrier_ray_moment_lower (L M : ℕ) (hM : 2 ≤ M) (hL : M ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, L+1 < q →
      let F (b : ℝ) : ℂ := offsetCarrier L q b
      c * (q:ℝ)^M ≤ ∫ ξ in Ioi (0:ℝ), |ξ|^M * ‖(𝓕 F) ξ‖^2 := by
  let a := (windowMass L / 2)^2 / (2*(2*π)^2)
  have ha : 0 < a := by unfold a; have := windowMass_pos L; positivity
  let r := Real.sqrt (a/4)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r^2 = a/4 := Real.sq_sqrt (by positivity)
  refine ⟨(a/2*r^(M-2))/2, by positivity, fun q hq ↦ ?_⟩
  let f := offsetCarrier L q
  let F (b : ℝ) : ℂ := f b
  let W (x : ℝ) := ‖(𝓕 F) x‖^2
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hreg : ContDiff ℝ (1:ℕ) f := carrier_reg (by
    have hh : (2:ℝ) ≤ L := by exact_mod_cast hM.trans hL
    push_cast; linarith) q
  obtain ⟨hWi, hWe⟩ := offset_fourier_moment 0 (hreg.of_le zero_le) (carrier_compact L q)
  simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hWi hWe
  obtain ⟨h₂i, h₂e⟩ := offset_fourier_moment 1 hreg (carrier_compact L q)
  have hconst : (2*π)^2 ≠ 0 := by positivity
  have eq₂ (x : ℝ) : ((2*π*|x|)^1 * ‖(𝓕 F) x‖)^2 = (2*π)^2 * (|x|^2 * W x) := by dsimp only [W]; ring
  change Integrable (fun x ↦ ((2*π*|x|)^1 * ‖(𝓕 F) x‖)^2) at h₂i
  simp only [eq₂] at h₂i
  have hI₂ := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hconst) _).mp h₂i
  change (∫ x, ((2*π*|x|)^1 * ‖(𝓕 F) x‖)^2) = _ at h₂e
  simp only [eq₂, integral_const_mul, Function.iterate_one] at h₂e
  have h₂ : a * (q:ℝ)^2 ≤ ∫ x, |x|^2*W x := by
    have hl := carrier_derivative_lower (by omega : 1 ≤ L) hq
    change _ ≤ ∫ x, (deriv f x)^2 at hl
    rw [← h₂e] at hl
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨_, _, H⟩ := weightedOffset_fourier_band M
    (show (M:ℝ) < L+1/2 by
      have hl : (M:ℝ) ≤ L := by exact_mod_cast hL
      linarith only [hl])
    (Nat.cast_nonneg M) (show (M:ℝ) ≤ 2*M by linarith [Nat.cast_nonneg (α := ℝ) M])
  obtain ⟨hi, _⟩ := H q (Polynomial.Chebyshev.T ℝ (q:ℤ)) (by simp [Polynomial.Chebyshev.natDegree_T])
  rw [← offsetCarrier_eq_weightedOffset] at hi
  have hcF : Integrable F volume := (Complex.continuous_ofReal.comp (offsetCarrier_continuous L q)).integrable_of_hasCompactSupport
    ((carrier_compact L q).comp_left (g := Complex.ofRealCLM) rfl)
  have hcW : Continuous W := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hcF).norm.pow 2
  have hMi : Integrable (fun x : ℝ ↦ |x|^M * W x) := hi.mono'
    ((continuous_abs.pow M).mul hcW).aestronglyMeasurable (.of_forall fun x ↦ by
      change ‖|x|^M * W x‖ ≤ (1+|x|)^(M:ℝ)*W x
      rw [Real.norm_of_nonneg (by dsimp [W]; positivity), Real.rpow_natCast]
      gcongr
      exact le_add_of_nonneg_left zero_le_one)
  have h := moments_upgrade M hM hr hr' hq₀ (fun x ↦ sq_nonneg _) hWi hI₂ hMi
    (hWe.le.trans (carrier_energy_le L q)) h₂
  have hpar : (fun x ↦ F (-x)) = ((-1:ℂ)^q) • F := by
    funext x
    simp [F, f, offsetCarrier_parity, smul_eq_mul]
  have hsym (x : ℝ) : W (-x) = W x := by
    simp only [W, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg, hpar]
    rw [Real.fourier_eq, Real.fourier_eq]
    simp only [Pi.smul_apply, ← smul_comm ((-1:ℂ)^q)]
    rw [integral_smul, norm_smul]
    simp
  have hab (x : ℝ) : (abs |x|)^M * W |x| = |x|^M * W x := by
    rw [abs_abs]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hsym]
  have hhalf := integral_comp_abs (f := fun x : ℝ ↦ |x|^M*W x)
  simp only [hab] at hhalf
  change _ ≤ ∫ x in Ioi (0:ℝ), |x|^M*W x
  change _ ≤ ∫ x, |x|^M * W x at h
  linarith only [h,hhalf]

end ShallowSobolev
