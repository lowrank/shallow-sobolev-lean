module

public import ShallowSobolev.LacunaryEnergy

/-! # Summing the offset bands of the Fourier cone

At a fixed real Fourier variable `r` the weights
`min (q/(1+|r|)) ((1+|r|)/q)` sum to at most four over separated scales.
Weighted Cauchy--Schwarz and the adjacent Fourier estimates therefore give
a square sum of band energies, with no dependence on the number of bands.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Polynomial Finset Filter
open scoped Real

namespace ShallowSobolev

private theorem schur_scales (I : Finset ℕ) (q : ℕ → ℝ) {w : ℝ} (hw : 0 < w)
    (hq : ∀ i ∈ I, 0 < q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) :
    ∑ i ∈ I, min (q i/w) (w/q i) ≤ 4 := by
  classical
  let t (i : ℕ) := min (q i/w) (w/q i)
  let L := I.filter (fun i ↦ q i ≤ w)
  let H := I.filter (fun i ↦ ¬q i ≤ w)
  have hl : (∑ i ∈ L, t i) ≤ 2 := by
    have hs := geometric_sum_le L q hw.le (fun i hi ↦ (mem_filter.mp hi).2)
      (fun i hi j hj ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    calc
      _ ≤ ∑ i ∈ L, q i/w := sum_le_sum (fun i _ ↦ min_le_left ..)
      _ ≤ _ := by rw [← sum_div,div_le_iff₀ hw]; exact hs
  have hh : (∑ i ∈ H, t i) ≤ 2 := by
    have hs : ∑ i ∈ H, (q i)⁻¹ ≤ 2*w⁻¹ := by
      apply geometric_sum_le (ι := OrderDual ℕ) H (fun i ↦ (q i)⁻¹) (inv_nonneg.mpr hw.le)
      · intro i hi
        exact inv_anti₀ hw (le_of_not_ge (mem_filter.mp hi).2)
      · intro i hi j hj hij
        have hqi := hq i (mem_filter.mp hi).1
        have hqj := hq j (mem_filter.mp hj).1
        have h := hsep j (mem_filter.mp hj).1 i (mem_filter.mp hi).1 hij
        simpa [div_eq_mul_inv] using (div_le_div_iff₀ hqi hqj).mpr (by linarith : 2*q j ≤ 1*q i)
    calc
      _ ≤ ∑ i ∈ H, w*(q i)⁻¹ := sum_le_sum (fun i _ ↦ by change min (q i/w) (w/q i) ≤ _; rw [← div_eq_mul_inv]; exact min_le_right ..)
      _ = w*(∑ i ∈ H, (q i)⁻¹) := (mul_sum ..).symm
      _ ≤ w*(2*w⁻¹) := mul_le_mul_of_nonneg_left hs hw.le
      _ = 2 := by field_simp
  have he := sum_filter_add_sum_filter_not I (fun i ↦ q i ≤ w) t
  change (∑ i ∈ I, t i) ≤ _
  rw [← he]; exact (add_le_add hl hh).trans_eq (by norm_num)

private theorem schur_square (I : Finset ℕ) (q g : ℕ → ℝ) {w : ℝ} (hw : 0 < w)
    (hq : ∀ i ∈ I, 0 < q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) :
    (∑ i ∈ I, g i)^2 ≤ 4*∑ i ∈ I, (w/q i+q i/w)*(g i)^2 := by
  let t (i : ℕ) := min (q i/w) (w/q i)
  let f (i : ℕ) := (w/q i+q i/w)*(g i)^2
  have hn (i : ℕ) (hi : i∈I) : 0 ≤ f i := by dsimp [f]; positivity [hq i hi]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul I (f := t) (g := f)
    (fun i hi ↦ le_min (div_nonneg (hq i hi).le hw.le) (div_nonneg hw.le (hq i hi).le)) hn ?_).trans
    (mul_le_mul_of_nonneg_right (schur_scales I q hw hq hsep) (sum_nonneg hn))
  intro i hi
  have he : w/q i*(q i/w)=1 := by field_simp [(hq i hi).ne',hw.ne']
  have hb : 1 ≤ t i*(w/q i+q i/w) := by
    dsimp [t]; rcases le_total (q i/w) (w/q i) with h|h
    · rw [min_eq_left h]; nlinarith [sq_nonneg (q i/w)]
    · rw [min_eq_right h]; nlinarith [sq_nonneg (w/q i)]
  simpa only [f,← mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hb (sq_nonneg (g i))

private theorem offset_natural_band (N b : ℕ) {σ : ℝ} (hσ : (N:ℝ)<σ) (hb : b ≤ 2*N) :
    ∃ C : ℝ, 0<C ∧ ∀ (Q : ℕ) (P : ℝ[X]), P.natDegree < Q →
      let f (x : ℝ) : ℂ := weightedOffset σ P x
      Integrable (fun r ↦ (1+|r|)^b*‖𝓕 f r‖^2) ∧
      (∫ r, (1+|r|)^b*‖𝓕 f r‖^2) ≤ C*(Q:ℝ)^b*angleEnergy P := by
  obtain ⟨C,hC,H⟩ := weightedOffset_fourier_band N hσ (a := (b:ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast hb)
  refine ⟨C,hC,fun Q P hQ ↦ ?_⟩
  have hl : Q-1+1=Q := by omega
  have he : ((Q-1:ℕ):ℝ)+1=(Q:ℝ) := by exact_mod_cast hl
  simpa only [Real.rpow_natCast,he] using H (Q-1) P (by omega)

/-- For separated band edges, arbitrary offset polynomials with degrees
below their respective edge have a uniform square-summed Fourier estimate.
The polynomial in each band may depend on other parameters. -/
theorem sum_offset_bands (N b : ℕ) {σ : ℝ} (hσ : (N:ℝ) < σ) (hN : b+2 ≤ 2*N) :
    ∃ C : ℝ, 0<C ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ) (P : ℕ → ℝ[X]),
      (∀ i ∈ I, (P i).natDegree < q i) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) →
      let F (x : ℝ) : ℂ := weightedOffset σ (∑ i ∈ I, P i) x
      Integrable (fun r ↦ (1+|r|)^(b+1)*‖𝓕 F r‖^2) ∧
      (∫ r, (1+|r|)^(b+1)*‖𝓕 F r‖^2) ≤ C*∑ i ∈ I, (q i:ℝ)^(b+1)*angleEnergy (P i) := by
  obtain ⟨A,hA,HA⟩ := offset_natural_band N b hσ (by omega)
  obtain ⟨B,hB,HB⟩ := offset_natural_band N (b+2) hσ hN
  refine ⟨4*(A+B),by positivity,fun I q P hP hsep ↦ ?_⟩
  let F (i : ℕ) (x : ℝ) : ℂ := weightedOffset σ (P i) x
  let W (r : ℝ) := 1+|r|
  let U (i : ℕ) (r : ℝ) := ‖𝓕 (F i) r‖^2
  let G (i : ℕ) (r : ℝ) := (q i:ℝ)⁻¹*(W r^(b+2)*U i r)+(q i:ℝ)*(W r^b*U i r)
  have hq (i : ℕ) (hi : i∈I) : 0<(q i:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hP i hi))
  have hGi (i : ℕ) (hi : i∈I) : Integrable (G i) :=
    (((HB _ _ (hP i hi)).1.const_mul _).add ((HA _ _ (hP i hi)).1.const_mul _))
  have hσ' := (Nat.cast_nonneg N).trans_lt hσ
  have hi (i : ℕ) : Integrable (F i) :=
    (Complex.continuous_ofReal.comp (continuous_weightedOffset hσ'.le _)).integrable_of_hasCompactSupport
      ((compact_weightedOffset hσ' _).comp_left (g := Complex.ofReal) rfl)
  let T (x : ℝ) : ℂ := weightedOffset σ (∑ i ∈ I, P i) x
  have hT (r : ℝ) : 𝓕 T r=∑ i ∈ I, 𝓕 (F i) r := by
    have he : T=(fun x ↦ ∑ i ∈ I, F i x) := by
      funext x; simp only [T,F,weightedOffset,eval_finsetSum,Finset.mul_sum,Complex.ofReal_sum]
    rw [he]; simp only [Real.fourier_eq,Finset.smul_sum]
    exact integral_finsetSum _ (fun i _ ↦ (Real.fourierIntegral_convergent_iff r).mpr (hi i))
  have hp (r : ℝ) : W r^(b+1)*‖𝓕 T r‖^2 ≤ 4*(∑ i ∈ I, G i r) := by
    have hw : 0 < W r := by dsimp [W]; positivity
    have H := schur_square I (fun i ↦ (q i:ℝ)) (fun i ↦ ‖𝓕 (F i) r‖) hw hq
      (fun i hi j hj hij ↦ by exact_mod_cast hsep i hi j hj hij)
    rw [hT]
    calc
      _ ≤ W r^(b+1)*(∑ i ∈ I, ‖𝓕 (F i) r‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _) (pow_nonneg hw.le _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left H (pow_nonneg hw.le _)).trans_eq (by
        rw [mul_left_comm,Finset.mul_sum]; congr 1
        apply sum_congr rfl; intro i hi
        dsimp [G,U]; rw [show b+2=(b+1)+1 by omega,pow_succ (W r) (b+1),pow_succ (W r) b]
        field_simp [(hq i hi).ne',hw.ne'])
  have hmajor := (integrable_finsetSum I hGi).const_mul (4:ℝ)
  have hTi : Integrable (fun r ↦ W r^(b+1)*‖𝓕 T r‖^2) := by
    have hm : Integrable T := (Complex.continuous_ofReal.comp (continuous_weightedOffset hσ'.le _)).integrable_of_hasCompactSupport
      ((compact_weightedOffset hσ' _).comp_left (g := Complex.ofReal) rfl)
    have hFT : Continuous (𝓕 T) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hm
    apply hmajor.mono' (((continuous_const.add continuous_abs).pow _).mul (hFT.norm.pow 2)).aestronglyMeasurable
    exact .of_forall fun r ↦ by change ‖W r^(b+1)*‖𝓕 T r‖^2‖ ≤ _; rw [Real.norm_of_nonneg (by dsimp [W]; positivity : 0 ≤ W r^(b+1)*‖𝓕 T r‖^2)]; exact hp r
  refine ⟨hTi,(integral_mono hTi hmajor hp).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum I hGi,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hb₀ := HA _ _ (hP i hi)
  have hb₂ := HB _ _ (hP i hi)
  change (∫ r, (q i:ℝ)⁻¹*(W r^(b+2)*U i r)+(q i:ℝ)*(W r^b*U i r)) ≤ _
  rw [integral_add (hb₂.1.const_mul _) (hb₀.1.const_mul _),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb₂.2 (inv_nonneg.mpr (hq i hi).le))
    (mul_le_mul_of_nonneg_left hb₀.2 (hq i hi).le)).trans_eq (by
      rw [show b+2=(b+1)+1 by omega,pow_succ (q i:ℝ) (b+1),pow_succ (q i:ℝ) b]; field_simp; ring)

end ShallowSobolev
