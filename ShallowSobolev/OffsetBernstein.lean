module

public import ShallowSobolev.OffsetPrimitive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Polynomial

/-! # An offset derivative estimate for a whole band

The substitution b = cos θ gives the Chebyshev measure. Its orthogonality
controls the derivative of a polynomial by its degree in the angle variable.
The powers of the window absorb the Jacobian when differentiating in b.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Polynomial.Chebyshev Real Finset Set

namespace ShallowSobolev

def angleEnergy (P : ℝ[X]) : ℝ := ∫ t in (0 : ℝ)..π, P.eval (cos t) ^ 2

private theorem angle_sq_sum (S : Finset ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∫ t in (0 : ℝ)..π, f i t * f j t = 0) :
    (∫ t in (0 : ℝ)..π, (∑ i ∈ S, f i t)^2) = ∑ i ∈ S, ∫ t in (0 : ℝ)..π, f i t ^ 2 := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun i t ↦ ∑ j ∈ S, f j t * f i t)
    (fun i _ ↦ (continuous_finsetSum _ (fun j _ ↦ (hf j).mul (hf i))).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (f := fun j t ↦ f j t * f i t) (fun j _ ↦ ((hf j).mul (hf i)).intervalIntegrable ..),
    sum_eq_single i]
  · exact fun j hj hji ↦ ho j hj i hi hji
  · simp [hi]

private theorem cos_orthogonal {i j : ℕ} (hne : i ≠ j) :
    ∫ t in (0 : ℝ)..π, cos (i*t) * cos (j*t) = 0 := by
  have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne
  rwa [integral_measureT_eq_integral_cos, show
    (fun θ ↦ (T ℝ (i : ℤ)).eval (cos θ) * (T ℝ (j : ℤ)).eval (cos θ)) =
    (fun θ ↦ cos (i*θ) * cos (j*θ)) by simp only [T_real_cos, Int.cast_natCast]] at h

private theorem sin_pair {i j : ℕ} (hn : i+j ≠ 0) :
    (∫ t in (0 : ℝ)..π, sin (i*t)*sin (j*t)) = ∫ t in (0 : ℝ)..π, cos (i*t)*cos (j*t) := by
  have h := integral_eval_T_real_measureT_of_ne_zero (n := ((i+j : ℕ) : ℤ)) (by exact_mod_cast hn)
  rw [integral_measureT_eq_integral_cos] at h
  simp only [T_real_cos, Nat.cast_add, Int.cast_add, Int.cast_natCast, add_mul, Real.cos_add] at h
  rw [intervalIntegral.integral_sub] at h
  · linarith
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem chebyshev_expansion {P : ℝ[X]} {Q : ℕ} (hP : P.natDegree ≤ Q) :
    ∃ c : ℕ → ℝ, ∀ t, P.eval (cos t) = ∑ i ∈ range (Q+1), c i * cos (i*t) := by
  have hm : P ∈ degreeLT ℝ (Q+1) := mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP)))
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio (Q+1) = range (Q+1) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨c, he⟩ := hm
  refine ⟨c, fun t ↦ ?_⟩
  rw [← he]
  simp only [eval_finsetSum, eval_smul, chebyshevTSequence, T_real_cos, Int.cast_natCast, smul_eq_mul]

/-- Bernstein's L² inequality for any polynomial in the angular chart. -/
theorem chebyshev_bernstein {P : ℝ[X]} {Q : ℕ} (hP : P.natDegree ≤ Q) :
    (∫ t in (0 : ℝ)..π, (sin t * P.derivative.eval (cos t)) ^ 2) ≤ (Q : ℝ)^2 * angleEnergy P := by
  obtain ⟨c, h⟩ := chebyshev_expansion hP
  let S := range (Q+1)
  let A (i : ℕ) (t : ℝ) := c i * cos (i*t)
  let B (i : ℕ) (t : ℝ) := c i * i * sin (i*t)
  have ha (i : ℕ) : Continuous (A i) := by unfold A; fun_prop
  have hb (i : ℕ) : Continuous (B i) := by unfold B; fun_prop
  have hD (t : ℝ) : sin t * P.derivative.eval (cos t) = ∑ i ∈ S, B i t := by
    have h₁ := (P.hasDerivAt (cos t)).comp t (Real.hasDerivAt_cos t)
    have h₂ := HasDerivAt.fun_sum (u := S) (fun i _ ↦
      (((Real.hasDerivAt_cos ((i:ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (i:ℝ))).const_mul (c i)))
    change HasDerivAt (fun t ↦ P.eval (cos t)) _ t at h₁
    rw [funext h] at h₁
    have hh := h₁.unique h₂
    dsimp only [B]
    simp only [mul_one] at hh
    simpa only [← Finset.sum_neg_distrib, neg_mul, mul_neg, neg_neg, neg_inj, mul_assoc,
      mul_left_comm, mul_comm] using congrArg Neg.neg hh
  have hA := angle_sq_sum S A ha (by
    intro i hi j hj hn
    have he (t : ℝ) : A i t * A j t = (c i*c j) * (cos (i*t)*cos (j*t)) := by dsimp [A]; ring
    simp only [he, intervalIntegral.integral_const_mul, cos_orthogonal hn, mul_zero])
  have hB := angle_sq_sum S B hb (by
    intro i hi j hj hn
    have he (t : ℝ) : B i t * B j t = (c i*i*(c j*j)) * (sin (i*t)*sin (j*t)) := by dsimp [B]; ring
    simp only [he, intervalIntegral.integral_const_mul, sin_pair (by omega : i+j ≠ 0),
      cos_orthogonal hn, mul_zero])
  have hE (i : ℕ) : (∫ t in (0 : ℝ)..π, B i t ^ 2) = (i:ℝ)^2 * ∫ t in (0 : ℝ)..π, A i t ^ 2 := by
    by_cases hi : i = 0
    · simp [hi, B]
    · simp only [A, B, mul_pow, intervalIntegral.integral_const_mul]
      have he := sin_pair (by omega : i+i ≠ 0)
      simp only [← sq] at he
      rw [he]; ring
  simp only [hD]
  change (∫ t in (0 : ℝ)..π, (∑ i ∈ S, B i t)^2) ≤ _
  rw [hB]
  unfold angleEnergy
  simp only [h]
  change _ ≤ (Q:ℝ)^2 * ∫ t in (0 : ℝ)..π, (∑ i ∈ S, A i t)^2
  rw [hA, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [hE]
  apply mul_le_mul_of_nonneg_right _ (intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ ↦ sq_nonneg _))
  exact pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast (show i ≤ Q from Nat.lt_succ_iff.mp (mem_range.mp hi))) 2


private theorem angleEnergy_nonneg (P : ℝ[X]) : 0 ≤ angleEnergy P :=
  intervalIntegral.integral_nonneg pi_pos.le (fun _ _ ↦ sq_nonneg _)

private theorem offsetDifferential_degree (s : ℝ) (P : ℝ[X]) :
    (offsetDifferential s P).natDegree ≤ P.natDegree + 2 := by
  unfold offsetDifferential
  apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · apply (natDegree_mul_le ..).trans
    have ha : (1 - (X : ℝ[X]) ^ 2).natDegree ≤ 2 := by
      apply (natDegree_sub_le ..).trans; simp
    have := natDegree_derivative_le P
    omega
  · apply (natDegree_mul_le ..).trans
    have ha := natDegree_mul_le (p := C (2 * (s+1))) (q := (X : ℝ[X]))
    simp only [natDegree_C, natDegree_X, zero_add] at ha
    omega

/-- Differentiation costs one factor of the maximum frequency in the angular L² norm. -/
theorem angleEnergy_offsetDifferential {P : ℝ[X]} {Q : ℕ} (hP : P.natDegree ≤ Q) (s : ℝ) :
    angleEnergy (offsetDifferential s P) ≤
      (2 * ((Q : ℝ)^2 + (2*(s+1))^2)) * angleEnergy P := by
  let f (t : ℝ) := sin t * P.derivative.eval (cos t)
  let g (t : ℝ) := P.eval (cos t)
  let c := 2*(s+1)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he (t : ℝ) : (offsetDifferential s P).eval (cos t) = sin t * f t - cos t * (c*g t) := by
    simp only [offsetDifferential, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, f, g, c]
    rw [← Real.sin_sq_add_cos_sq t]; ring
  have ht (t : ℝ) : ((offsetDifferential s P).eval (cos t))^2 ≤
      2 * (f t ^ 2 + c ^ 2 * g t ^ 2) := by
    have hs : sin t ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (cos t)]
    have hc : cos t ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (sin t)]
    rw [he]
    nlinarith only [sq_nonneg (sin t * f t + cos t * (c*g t)),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (f t)), mul_le_mul_of_nonneg_right hc (sq_nonneg (c*g t))]
  have hb := chebyshev_bernstein hP
  change (∫ t in (0 : ℝ)..π, f t ^ 2) ≤ (Q : ℝ)^2 * angleEnergy P at hb
  calc
    _ ≤ ∫ t in (0 : ℝ)..π, 2 * (f t ^ 2 + c ^ 2 * g t ^ 2) :=
      intervalIntegral.integral_mono_on pi_pos.le (by apply Continuous.intervalIntegrable; fun_prop)
        ((continuous_const.mul ((hf.pow 2).add (continuous_const.mul (hg.pow 2)))).intervalIntegrable ..)
        (fun t _ ↦ ht t)
    _ = 2 * ((∫ t in (0 : ℝ)..π, f t ^ 2) + c^2 * angleEnergy P) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (f := fun t ↦ f t ^ 2) (g := fun t ↦ c^2 * g t ^ 2) ((hf.pow 2).intervalIntegrable ..)
        ((continuous_const.mul (hg.pow 2)).intervalIntegrable ..), intervalIntegral.integral_const_mul]
      rfl
    _ ≤ _ := by dsimp only [c]; linarith

private theorem weightedOffset_energy {s : ℝ} (hs : 0 < s) (P : ℝ[X]) :
    (∫ b : ℝ, (weightedOffset s P b)^2) ≤ angleEnergy P := by
  let F (b : ℝ) := (weightedOffset s P b)^2
  have hF : Continuous F := (continuous_weightedOffset hs.le P).pow 2
  have hz (b : ℝ) (hb : b ∉ Ioc (-1 : ℝ) 1) : F b = 0 := by
    have hh : 1 - b ^ 2 ≤ 0 := by
      by_cases hx : b ≤ -1
      · nlinarith [sq_nonneg (b+1)]
      · have hp : 1 < b := lt_of_not_ge fun he ↦ hb ⟨lt_of_not_ge hx, he⟩
        nlinarith [sq_nonneg (b-1)]
    simp [F, weightedOffset, positivePower, max_eq_right hh, Real.zero_rpow hs.ne']
  change (∫ b, F b) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π)
    (fun t _ ↦ Real.hasDerivAt_cos t) continuous_sin.neg.continuousOn hF
  rw [cos_zero, cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hab : (∫ t in (0 : ℝ)..π, F (cos t) * sin t) = ∫ b in (-1 : ℝ)..1, F b := by
    simpa only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] using hsub
  rw [← hab]
  apply intervalIntegral.integral_mono_on pi_pos.le (((hF.comp continuous_cos).mul continuous_sin).intervalIntegrable ..)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro t _
  have hx : max (1 - cos t ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg (cos t)]) zero_le_one
  have hpow : (positivePower s (1 - cos t ^ 2))^2 ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (le_max_right ..) _) (Real.rpow_le_one (le_max_right ..) hx hs.le)
  calc
    _ ≤ F (cos t) := mul_le_of_le_one_right (sq_nonneg _) (sin_le_one _)
    _ ≤ _ := by
      simp only [F, weightedOffset, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hpow

/-- The square-integral estimate is uniform in all coefficients and in the number
of terms. The window exponent includes the number of derivatives at the outset. -/
theorem weightedOffset_band_derivatives {P : ℝ[X]} {Q : ℕ} (hP : P.natDegree ≤ Q)
    (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ b : ℝ, ((deriv^[N]) (weightedOffset (s+N) P) b)^2) ≤
      (2 * (((Q+2*N : ℕ) : ℝ)^2 + (2*(s+N))^2))^N * angleEnergy P := by
  induction N generalizing Q P with
  | zero => simpa using weightedOffset_energy hs P
  | succ N ih =>
    let R := offsetDifferential (s+N) P
    have hd : deriv (weightedOffset (s+(N+1 : ℕ)) P) = weightedOffset (s+N) R := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact funext fun b ↦ (hasDerivAt_weightedOffset (by positivity : 0 < s+N) P b).deriv
    rw [Function.iterate_succ_apply, hd]
    have hR : R.natDegree ≤ Q+2 := (offsetDifferential_degree _ _).trans (by omega)
    have h := ih hR
    have he : Q+2+2*N = Q+2*(N+1) := by omega
    rw [he] at h
    let K := 2 * (((Q+2*(N+1) : ℕ) : ℝ)^2 + (2*(s+(N+1 : ℕ)))^2)
    have hK : 0 ≤ K := by unfold K; positivity
    have hcomp : 2 * (((Q+2*(N+1) : ℕ) : ℝ)^2 + (2*(s+N))^2) ≤ K := by
      unfold K
      gcongr
      exact_mod_cast Nat.le_succ N
    have hcomp' : 2 * ((Q:ℝ)^2 + (2*(s+N+1))^2) ≤ K := by
      unfold K
      rw [Nat.cast_succ, ← add_assoc]
      gcongr
      exact_mod_cast Nat.le_add_right Q (2*(N+1))
    have hE : angleEnergy R ≤ K * angleEnergy P := (angleEnergy_offsetDifferential hP (s+N)).trans
      (mul_le_mul_of_nonneg_right hcomp' (angleEnergy_nonneg _))
    change _ ≤ K^(N+1) * angleEnergy P
    calc
      _ ≤ _ := h
      _ ≤ K^N * (K * angleEnergy P) := mul_le_mul (pow_le_pow_left₀ (by positivity) hcomp N)
        hE (angleEnergy_nonneg _) (pow_nonneg hK _)
      _ = _ := by rw [pow_succ]; exact (mul_assoc (K^N) K (angleEnergy P)).symm

end ShallowSobolev
