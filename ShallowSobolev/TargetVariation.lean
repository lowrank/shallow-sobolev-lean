module

public import ShallowSobolev.TargetChart

/-! # Total variation of the critical parameter density

Separation bounds the sum of the inverse frequency weights by two.
Consequently the target acts uniformly on bounded functions on the torus,
independently of the family length and of its first frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real InnerProductSpace

namespace ShallowSobolev

theorem separated_inverse_sum (I : Finset ℕ) (q : ℕ → ℕ) {β : ℝ} (hβ : 1≤β)
    (hq : ∀ i ∈ I, 1≤q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j) :
    ∑ i ∈ I, ((q i:ℝ)^β)⁻¹ ≤ 2 := by
  have h1 (i : ℕ) (hi : i∈I) : (1:ℝ)≤q i := by exact_mod_cast hq i hi
  have hp (i : ℕ) (hi : i∈I) := zero_lt_one.trans_le (h1 i hi)
  apply le_trans (sum_le_sum (g := fun i ↦ (q i:ℝ)⁻¹) ?_) ?_
  · intro i hi
    apply inv_anti₀ (hp i hi)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (h1 i hi) hβ
  · apply (geometric_sum_le (ι := OrderDual ℕ) I (fun i ↦ (q i:ℝ)⁻¹) zero_le_one ?_ ?_).trans_eq (by ring)
    · intro i hi; exact inv_le_one_of_one_le₀ (h1 i hi)
    · intro i hi j hj hij
      simpa only [div_eq_mul_inv,one_mul] using (div_le_div_iff₀ (hp i hi) (hp j hj)).mpr
        (show 2*(q j:ℝ)≤1*(q i:ℝ) by rw [one_mul]; exact_mod_cast hsep j hj i hi hij)

theorem offsetCarrier_bound (L q : ℕ) (b : ℝ) : |offsetCarrier L q b|≤1 := by
  have hb : Real.sqrt (1-b^2)≤1 := (Real.sqrt_le_one).mpr (by linarith [sq_nonneg b])
  rw [offsetCarrier,abs_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
  exact (mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) _)
    (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans (pow_le_one₀ (Real.sqrt_nonneg _) hb)

theorem signedOrbitAverage_bound {d : ℕ} (p : ℕ) (f : UnitAddTorus (Fin d) → ℝ) {B : ℝ}
    (hf : ∀ x, |f x|≤B) (x : UnitAddTorus (Fin d)) : |signedOrbitAverage p f x|≤B := by
  let N := (Fintype.card (NodeSymmetry d):ℝ)
  have hp : 0<N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos (α := NodeSymmetry d))
  unfold signedOrbitAverage
  rw [smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (inv_nonneg.mpr hp.le))
  calc
    _ ≤ N⁻¹ * ∑ _ : NodeSymmetry d, B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      apply sum_le_sum; intro g _
      cases hg : g.2 <;> simpa [hg] using hf (reflectedPoint g x)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; exact inv_mul_cancel_left₀ hp.ne' _

theorem bounded_target_response {h k : ℕ} (hh : 1≤h) (hk : 1≤k) (I : Finset ℕ) (q : ℕ → ℕ)
    (hI : I.Nonempty) (hq : ∀ i ∈ I, 1≤q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j)
    (c : ℝ) (v : UnitAddTorus (Fin (h+1)) → ℝ) {B : ℝ} (hv : ∀ x, |v x|≤B) :
    |targetTorusResponse k (criticalWindow (h+1) k) I q c v| ≤
      2 * |c| * B*(criticalParameterMeasure h).real univ := by
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  have hh' : (1:ℝ)≤h := by exact_mod_cast hh
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hβ : 1≤β := by dsimp [β]; push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr hk')]
  have hmass := separated_inverse_sum I q hβ hq hsep
  have hs : (Real.sqrt I.card)⁻¹≤1 := by
    apply inv_le_one_of_one_le₀
    exact (Real.one_le_sqrt).mpr (by exact_mod_cast (card_pos.mpr hI : 0<I.card))
  have hd (b : ℝ) : |criticalDensity h k I q b*positivePower (L+1/2) (1-b^2)|≤2 := by
    rw [criticalDensity_weight,abs_mul,abs_of_nonneg (by positivity : 0≤(Real.sqrt I.card)⁻¹)]
    apply (mul_le_of_le_one_left (abs_nonneg _) hs).trans
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ hmass
    apply sum_le_sum; intro i _
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((q i:ℝ)^β)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (offsetCarrier_bound ..)
  have hB : 0≤B := (abs_nonneg _).trans (hv 0)
  apply (norm_integral_le_of_norm_le_const (μ := criticalParameterMeasure h) (f := fun t ↦
    (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
    (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2))) ?_)
  apply Filter.Eventually.of_forall; intro t
  have ha : |lastAngularWindow t.1|≤1 := by
    have hc : |t.1.val (Fin.last h)|≤1 := by
      simpa only [← Real.norm_eq_abs,← mem_sphere_zero_iff_norm.mp t.1.property] using PiLp.norm_apply_le t.1.val (Fin.last h)
    simpa only [lastAngularWindow,abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hz := signedOrbitAverage_bound (k+1) v hv (nodeAngles t.1.val t.2)
  change |c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2*
    (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2))|≤_
  rw [show c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2*
        (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2)) =
      (criticalDensity h k I q t.2*positivePower (L+1/2) (1-t.2^2))*c*((-1:ℝ)^(k+1))*
        lastAngularWindow t.1*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2) by
      unfold coneRidgeWindow; field_simp]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  calc
    _ ≤ 2 * |c| * 1*B := by gcongr; simpa only [abs_mul] using hd t.2
    _ = _ := by ring

end ShallowSobolev
