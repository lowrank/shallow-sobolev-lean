module

public import ShallowSobolev.LacunaryEnergy
public import ShallowSobolev.RadialPolynomial

/-! # The density and radial polynomial of the endpoint construction -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Finset FourierTransform
open scoped Real InnerProductSpace

namespace ShallowSobolev

def normalizedEndpointDensity (L : ℕ) (β : ℝ) (I : Finset ℕ) (q : ℕ → ℕ) (b : ℝ) : ℝ :=
  (Real.sqrt I.card)⁻¹ * endpointOffsetDensity L β I q b

private theorem endpointDensity_polynomial (L : ℕ) (β : ℝ) (I : Finset ℕ) (q : ℕ → ℕ) :
    ∃ P : ℝ[X], ∀ b, |b| ≤ 1 → normalizedEndpointDensity L β I q b = P.eval b := by
  let Q := ∑ i ∈ I, ((q i:ℝ)^β)⁻¹ • Chebyshev.T ℝ (q i:ℤ)
  refine ⟨(Real.sqrt I.card)⁻¹ • ((1-X^2)^L * Q), fun b hb ↦ ?_⟩
  have hi := abs_le.mp hb
  have hx : 0 ≤ 1-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith only [hi.1] : 0 ≤ 1+b)]
  simp only [normalizedEndpointDensity,endpointOffsetDensity,weightedOffset,positivePower,max_eq_left hx,Real.rpow_natCast,
    Q,eval_smul,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_finsetSum,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- At the critical smoothness the normalized offset density has bounded
Fourier H^β energy independently of the number of frequencies. Its ridge
synthesis on the ball is a radial polynomial. -/
theorem endpointDensity_energy_and_polynomial (h k L N : ℕ) {β : ℝ}
    (hβ : 1 ≤ β) (hN : β+1 ≤ N) (hL : N < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ), I.Nonempty → (∀ i ∈ I, 1 ≤ q i) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) →
      let a := normalizedEndpointDensity L β I q
      let f (b : ℝ) : ℂ := a b
      Integrable (fun r : ℝ ↦ (1+|r|)^(2*β)*‖𝓕 f r‖^2) ∧
      (∫ r : ℝ, (1+|r|)^(2*β)*‖𝓕 f r‖^2) ≤ C ∧
      ∃ Q : ℝ[X], ∀ x : Space (h+1), ‖x‖ ≤ 1 →
        (∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ,(⟪x,u.val⟫_ℝ-b)^k*a b)
          ∂(volume : Measure (Space (h+1))).toSphere) = Q.eval (‖x‖^2) := by
  obtain ⟨C,hC,H⟩ := lacunary_offset_energy N (σ := (L:ℝ)) (by exact_mod_cast hL) hβ hN
  refine ⟨C,hC, fun I q hI hq hsep ↦ ?_⟩
  obtain ⟨hi,he⟩ := H I q hq hsep
  obtain ⟨P,hP⟩ := endpointDensity_polynomial L β I q
  have hc : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  let t := (Real.sqrt I.card)⁻¹
  let a := normalizedEndpointDensity L β I q
  let f (b : ℝ) : ℂ := endpointOffsetDensity L β I q b
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hf : (fun b ↦ (a b:ℂ)) = (fun b ↦ (t:ℂ)*f b) := by funext b; exact Complex.ofReal_mul ..
  have heq (r : ℝ) : (1+|r|)^(2*β)*‖𝓕 (fun b ↦ (a b:ℂ)) r‖^2 =
      t^2*((1+|r|)^(2*β)*‖𝓕 f r‖^2) := by
    rw [hf,fourier_line_scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    ring
  refine ⟨?_, ?_, radial_polynomial_synthesis h k a hP⟩
  · change Integrable (fun r : ℝ ↦ (1+|r|)^(2*β)*‖𝓕 (fun b ↦ (a b:ℂ)) r‖^2)
    simp only [heq]; exact hi.const_mul _
  · change (∫ r : ℝ, (1+|r|)^(2*β)*‖𝓕 (fun b ↦ (a b:ℂ)) r‖^2) ≤ C
    simp only [heq,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans_eq
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hc.le]; field_simp

end ShallowSobolev
