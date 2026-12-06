module

public import ShallowSobolev.TargetChart

/-! # The diagonal term of the critical target

The test and density windows combine to one Chebyshev window. The
product-to-sum identity makes all well separated cross terms vanish and
identifies the mass of the uncorrected diagonal exactly.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set
open scoped Real

namespace ShallowSobolev

private theorem offset_product {L r m : ℕ} (hr : r≤m) (b : ℝ) :
    offsetCarrier L m b*Real.cos (r*Real.arccos b)=
      (offsetCarrier L (m+r) b+offsetCarrier L (m-r) b)/2 := by
  have H := Real.two_mul_cos_mul_cos ((m:ℝ)*Real.arccos b) ((r:ℝ)*Real.arccos b)
  simp only [offsetCarrier,Nat.cast_add,Nat.cast_sub hr,add_mul,sub_mul]
  rw [← mul_add]
  linear_combination Real.sqrt (1-b^2)^(2*L+1)/2 * H

private theorem carrier_mean_zero (L m : ℕ) (hm : 2*L+2<m) :
    (∫ b in (-1:ℝ)..1, offsetCarrier L m b)=0 := by
  simpa using offsetCarrier_moment 0 L m (Or.inl (by omega))

private theorem offset_product_integral_le {L r m : ℕ} (hr : r≤m) :
    (∫ b in (-1:ℝ)..1, offsetCarrier L m b*Real.cos (r*Real.arccos b)) =
      ((∫ b in (-1:ℝ)..1, offsetCarrier L (m+r) b)+(∫ b in (-1:ℝ)..1, offsetCarrier L (m-r) b))/2 := by
  simp_rw [offset_product hr,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add ((offsetCarrier_continuous ..).intervalIntegrable ..)
    ((offsetCarrier_continuous ..).intervalIntegrable ..)]

theorem offset_product_off_diagonal (L r m : ℕ) (hr : m+2*L+2<r ∨ r+2*L+2<m) :
    (∫ b in (-1:ℝ)..1, offsetCarrier L m b*Real.cos (r*Real.arccos b))=0 := by
  obtain h|h := hr
  · have H : (fun b ↦ offsetCarrier L m b*Real.cos (r*Real.arccos b)) =
        (fun b ↦ offsetCarrier L r b*Real.cos (m*Real.arccos b)) := by
      funext b; simp only [offsetCarrier]; ring
    rw [H,offset_product_integral_le (by omega),carrier_mean_zero L _ (by omega),carrier_mean_zero L _ (by omega)]
    norm_num
  · rw [offset_product_integral_le (by omega),carrier_mean_zero L _ (by omega),carrier_mean_zero L _ (by omega)]
    norm_num

theorem offset_product_diagonal (L q : ℕ) (hq : L+1<q) :
    (∫ b in (-1:ℝ)..1, offsetCarrier L q b*Real.cos (q*Real.arccos b))=windowMass L/2 := by
  rw [offset_product_integral_le le_rfl,carrier_mean_zero L _ (by omega),Nat.sub_self,zero_add,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro b hb; apply offsetCarrier_zero
  rcases le_or_gt b (-1) with h|h
  · exact (show 1≤-b by linarith).trans (neg_le_abs b)
  · exact (le_of_not_ge (fun h' ↦ hb ⟨h,h'⟩)).trans (le_abs_self b)

/-- For the given frequency the response of the weighted density is exactly
half the fixed window mass times its own coefficient. The statement includes
the normalization by the square root of the number of frequencies. -/
theorem critical_density_diagonal (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) {j : ℕ} (hj : j∈I)
    (hq : 2*criticalWindow (h+1) k+1<q j)
    (hsep : ∀ i ∈ I, i≠j → q i+4*criticalWindow (h+1) k+2<q j ∨ q j+4*criticalWindow (h+1) k+2<q i) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    (∫ b in (-1:ℝ)..1, criticalDensity h k I q b*positivePower (L+1/2) (1-b^2)*
      Real.cos ((q j:ℝ)*Real.arccos b)) = (Real.sqrt I.card)⁻¹*((q j:ℝ)^β)⁻¹*(windowMass (2*L)/2) := by
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  let A (i : ℕ) := ((q i:ℝ)^β)⁻¹
  let G (i : ℕ) (b : ℝ) := offsetCarrier (2*L) (q i) b*Real.cos ((q j:ℝ)*Real.arccos b)
  have he (b : ℝ) : criticalDensity h k I q b * positivePower (L+1/2) (1-b^2)*Real.cos ((q j:ℝ)*Real.arccos b) =
      (Real.sqrt I.card)⁻¹*∑ i ∈ I, A i*G i b := by
    rw [criticalDensity_weight,mul_assoc,Finset.sum_mul]
    congr 1; apply sum_congr rfl; intro i _; dsimp only [G,A,β,L]; ring
  dsimp only
  change (∫ b in (-1:ℝ)..1, criticalDensity h k I q b*positivePower (L+1/2) (1-b^2)*Real.cos ((q j:ℝ)*Real.arccos b)) = _
  simp only [he,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (show Continuous (fun b ↦ A i*G i b) from
    continuous_const.mul ((offsetCarrier_continuous ..).mul (by fun_prop))).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul]
  rw [sum_eq_single j]
  · rw [show (∫ b in (-1:ℝ)..1, G j b)=_ from offset_product_diagonal _ _ hq]
    dsimp only [A,β,L]; ring
  · intro i hi hij
    rw [show (∫ b in (-1:ℝ)..1, G i b)=0 from offset_product_off_diagonal _ _ _
      (by obtain H|H := hsep i hi hij <;> dsimp [L] <;> omega),mul_zero]
  · exact fun hh ↦ (hh hj).elim

end ShallowSobolev
