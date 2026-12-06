module

public import ShallowSobolev.CarrierLift
public import ShallowSobolev.CellCounts

/-! # Squared Fourier energy of a separated family of offset densities

For two frequencies q ≤ Q, shift one power of the Fourier weight from the
large frequency to the small one. The product of the two estimates gains
q/Q. Summing this ratio over the preceding frequencies costs a constant.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial FourierTransform Finset
open scoped Real ENNReal

namespace ShallowSobolev

private theorem lacunary_double_sum {ι : Type*} [LinearOrder ι] (I : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ I, 0 < q i) (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j)
    (D : ι → ι → ℝ) (hD : ∀ i j, D i j = D j i) (hdiag : ∀ i, 0 ≤ D i i) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → D i j ≤ B * (q i/q j)) :
    ∑ i ∈ I, ∑ j ∈ I, D i j ≤ 4*B*I.card := by
  classical
  let A (i j : ι) := if i ≤ j then D i j else 0
  have hsum (j : ι) (hj : j ∈ I) : ∑ i ∈ I, A i j ≤ 2*B := by
    let S := I.filter (· ≤ j)
    have hs (i : ι) (hi : i ∈ S) := (mem_filter.mp hi).1
    have hl (i : ι) (hi : i ∈ S) := (mem_filter.mp hi).2
    have hmass := geometric_sum_le S q (hq j hj).le (fun i hi ↦ by
      rcases (hl i hi).lt_or_eq with h|h
      · linarith [hsep i (hs i hi) j hj h, hq i (hs i hi)]
      · simp [h]) (fun i hi j hj ↦ hsep i (hs _ hi) j (hs _ hj))
    calc
      _ = ∑ i ∈ S, D i j := by simp [A,S,sum_filter]
      _ ≤ ∑ i ∈ S, B * (q i/q j) := sum_le_sum fun i hi ↦ hbound i (hs _ hi) j hj (hl _ hi)
      _ = B * ((∑ i ∈ S, q i)/q j) := by rw [← mul_sum, sum_div]
      _ ≤ B*2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hq j hj)).mpr hmass) hB
      _ = _ := mul_comm ..
  have hd (i j : ι) : D i j ≤ A i j + A j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [A,h.le,h.not_ge]
    · simpa [A] using hdiag i
    · simp [A,h.le,h.not_ge,hD i j]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (A i j + A j i) := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hd i j
    _ = 2 * ∑ j ∈ I, ∑ i ∈ I, A i j := by
      simp only [sum_add_distrib, two_mul]; rw [sum_comm (f := A)]
    _ ≤ 2 * ∑ _j ∈ I, 2*B := mul_le_mul_of_nonneg_left (sum_le_sum hsum) (by norm_num)
    _ = _ := by simp; ring

private theorem lacunary_weighted_energy {ι : Type*} [LinearOrder ι] (I : Finset ι)
    (q : ι → ℝ) (hq : ∀ i ∈ I, 0 < q i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j)
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (hn : ∀ i r, 0 ≤ g i r)
    {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ i ∈ I, let X := fun r ↦ ((1+|r|)/q i * g i r)^2
                    let Y := fun r ↦ (q i/(1+|r|) * g i r)^2
                    Integrable X ∧ Integrable Y ∧ (∫ r, X r) ≤ B ∧ (∫ r, Y r) ≤ B) :
    Integrable (fun r ↦ (∑ i ∈ I, g i r)^2) ∧
    (∫ r, (∑ i ∈ I, g i r)^2) ≤ 4*B*I.card := by
  classical
  let X i (r : ℝ) := (1+|r|)/q i * g i r
  let Y i (r : ℝ) := q i/(1+|r|) * g i r
  let D i j := ∫ r, g i r * g j r
  have hc i j := (hg i).mul (hg j)
  have bounds (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      Integrable (fun r ↦ g i r*g j r) ∧ D i j ≤ B*(q i/q j) := by
    let a := q i/(2*q j)
    have ha : 0 ≤ a := by dsimp [a]; positivity [hq i hi,hq j hj]
    let W (r : ℝ) := a*(X i r^2+Y j r^2)
    have hW : Integrable W := (((H i hi).1).add (H j hj).2.1).const_mul a
    have he (r : ℝ) : g i r*g j r ≤ W r := by
      have hprod : a*(2*X i r*Y j r) = g i r*g j r := by
        dsimp [a,X,Y]; field_simp [ne_of_gt (hq i hi), ne_of_gt (hq j hj), show (1+|r|:ℝ) ≠ 0 by positivity]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (X i r-Y j r)]) ha
    have hin := hW.mono' (hc i j).aestronglyMeasurable (.of_forall fun r ↦ by
      simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn i r) (hn j r))] using he r)
    refine ⟨hin, (integral_mono hin hW he).trans ?_⟩
    change (∫ r, a*(X i r^2+Y j r^2)) ≤ _
    rw [integral_const_mul,integral_add (H i hi).1 (H j hj).2.1]
    calc
      _ ≤ a*(B+B) := mul_le_mul_of_nonneg_left (add_le_add (H i hi).2.2.1 (H j hj).2.2.2) ha
      _ = _ := by dsimp [a]; ring
  have he (r : ℝ) : (∑ i ∈ I, g i r)^2 = ∑ i ∈ I, ∑ j ∈ I, g i r*g j r := by
    rw [pow_two,sum_mul]; simp only [mul_sum]
  simp only [he]
  refine ⟨integrable_finsetSum _ (fun i hi ↦ integrable_finsetSum _ (fun j hj ↦ (bounds i hi j hj).1)), ?_⟩
  rw [integral_finsetSum _ (fun i hi ↦ integrable_finsetSum _ (fun j hj ↦ (bounds i hi j hj).1))]
  apply le_trans _ (lacunary_double_sum I q hq hsep D (fun i j ↦ by dsimp [D]; rw [show (fun r ↦ g i r * g j r) = (fun r ↦ g j r * g i r) from funext fun _ ↦ mul_comm ..])
    (fun i ↦ integral_nonneg (fun r ↦ mul_self_nonneg _)) hB
    (fun i hi j hj _ ↦ (bounds i hi j hj).2))
  apply sum_le_sum
  intro i hi
  exact le_of_eq (integral_finsetSum _ (fun j hj ↦ (bounds i hi j hj).1))

private def offsetMode (σ : ℝ) (q : ℕ) (b : ℝ) : ℂ := weightedOffset σ (Chebyshev.T ℝ (q:ℤ)) b

private def spectralAmplitude (σ β : ℝ) (q : ℕ) (r : ℝ) : ℝ :=
  ((1+|r|)/(q:ℝ))^β * ‖𝓕 (offsetMode σ q) r‖

private theorem mode_integrable {σ : ℝ} (hσ : 0 < σ) (q : ℕ) : Integrable (offsetMode σ q) :=
  (Complex.continuous_ofReal.comp (continuous_weightedOffset hσ.le _)).integrable_of_hasCompactSupport
    ((compact_weightedOffset hσ _).comp_left (g := Complex.ofRealCLM) rfl)

private theorem amplitude_energy (N : ℕ) {σ β : ℝ} (hσ : (N:ℝ) < σ) (hβ : 0 ≤ β) (hN : β ≤ N) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 1 ≤ q → Integrable (fun r ↦ spectralAmplitude σ β q r ^ 2) ∧
      (∫ r, spectralAmplitude σ β q r ^ 2) ≤ B := by
  let a := 2*β
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨C,hC,H⟩ := weightedOffset_fourier_band N hσ ha (show a ≤ 2*N by dsimp [a]; linarith)
  refine ⟨C*2^a*Real.pi, by positivity, fun q hq ↦ ?_⟩
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans_le hq'
  obtain ⟨hi,he⟩ := H q (Chebyshev.T ℝ (q:ℤ)) (by simp [Chebyshev.natDegree_T])
  let W (r : ℝ) := (1+|r|)^a * ‖𝓕 (offsetMode σ q) r‖^2
  have heq (r : ℝ) : spectralAmplitude σ β q r^2 = ((q:ℝ)^a)⁻¹ * W r := by
    rw [spectralAmplitude,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (1+|r|)/(q:ℝ)),
      show β*↑(2:ℕ) = a by dsimp [a]; ring,Real.div_rpow (by positivity) hq₀.le]
    dsimp only [W]; ring
  simp only [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ ((q:ℝ)^a)⁻¹ * (C * ((q:ℝ)+1)^a * angleEnergy (Chebyshev.T ℝ (q:ℤ))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ((q:ℝ)^a)⁻¹ * (C * (2*(q:ℝ))^a * Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ (carrier_angleEnergy_le q)
        (intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ ↦ sq_nonneg _)) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ha) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) hq₀.le]; field_simp

/-- The actual offset density in the radial target before division by the
square root of the number of frequencies. The window is extended by zero. -/
def endpointOffsetDensity (σ β : ℝ) (I : Finset ℕ) (q : ℕ → ℕ) (b : ℝ) : ℝ :=
  ∑ i ∈ I, ((q i:ℝ)^β)⁻¹ * weightedOffset σ (Chebyshev.T ℝ (q i:ℤ)) b

private theorem fourier_finite_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (hi : ∀ i ∈ I, Integrable (f i)) (r : ℝ) :
    𝓕 (fun b ↦ ∑ i ∈ I, f i b) r = ∑ i ∈ I, 𝓕 (f i) r := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  exact integral_finsetSum _ (fun i hi' ↦ (Real.fourierIntegral_convergent_iff r).mpr (hi i hi'))

/-- The H^β Fourier energy of the density is at most a constant times the
number of separated frequencies, uniformly in their positions. -/
theorem lacunary_offset_energy (N : ℕ) {σ β : ℝ} (hσ : (N:ℝ) < σ) (hβ : 1 ≤ β) (hN : β+1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ), (∀ i ∈ I, 1 ≤ q i) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → 2*q i ≤ q j) →
      let f (b : ℝ) : ℂ := endpointOffsetDensity σ β I q b
      Integrable (fun r : ℝ ↦ (1+|r|)^(2*β) * ‖𝓕 f r‖^2) ∧
        (∫ r : ℝ, (1+|r|)^(2*β) * ‖𝓕 f r‖^2) ≤ C*I.card := by
  classical
  obtain ⟨B,hB,Hb⟩ := amplitude_energy N hσ (show 0 ≤ β+1 by linarith) hN
  obtain ⟨D,hD,Hd⟩ := amplitude_energy N hσ (sub_nonneg.mpr hβ) (show β-1 ≤ N by linarith)
  let K := max B D
  have hK : 0 < K := hB.trans_le (le_max_left ..)
  have hs : 0 < σ := lt_of_le_of_lt (Nat.cast_nonneg _) hσ
  refine ⟨4*K,by positivity,fun I q hq hsep ↦ ?_⟩
  let g i := spectralAmplitude σ β (q i)
  have hq' (i : ℕ) (hi : i ∈ I) : 0 < (q i:ℝ) := by exact_mod_cast (hq i hi)
  have hag (i : ℕ) : Continuous (g i) := by
    have hf : Continuous (𝓕 (offsetMode σ (q i))) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner (mode_integrable hs (q i))
    exact (Continuous.rpow_const (by fun_prop : Continuous fun r : ℝ ↦ (1+|r|)/(q i:ℝ))
      (fun _ ↦ Or.inr (by linarith))).mul hf.norm
  have hn i r : 0 ≤ g i r := by dsimp [g,spectralAmplitude]; positivity
  have H := lacunary_weighted_energy I (fun i ↦ (q i:ℝ)) hq' (fun i hi j hj hij ↦ by exact_mod_cast hsep i hi j hj hij)
    g hag hn (B := K) hK.le
  have hsum := H (fun i hi ↦ by
    have hw (r : ℝ) : 0 < (1+|r|)/(q i:ℝ) := div_pos (by positivity) (hq' i hi)
    have hx (r : ℝ) : (1+|r|)/(q i:ℝ) * g i r = spectralAmplitude σ (β+1) (q i) r := by
      dsimp [g,spectralAmplitude]; rw [Real.rpow_add (hw r),Real.rpow_one]; ring
    have hy (r : ℝ) : (q i:ℝ)/(1+|r|) * g i r = spectralAmplitude σ (β-1) (q i) r := by
      dsimp [g,spectralAmplitude]; rw [Real.rpow_sub (hw r),Real.rpow_one, div_div_eq_mul_div]; ring
    simp only [hx,hy]
    exact ⟨(Hb _ (hq i hi)).1,(Hd _ (hq i hi)).1,
      (Hb _ (hq i hi)).2.trans (le_max_left ..),(Hd _ (hq i hi)).2.trans (le_max_right ..)⟩)
  let f (b : ℝ) : ℂ := endpointOffsetDensity σ β I q b
  let c i := ((q i:ℝ)^β)⁻¹
  have hi (i : ℕ) : Integrable (fun b ↦ (c i:ℂ)*offsetMode σ (q i) b) := (mode_integrable hs _).const_mul _
  have hfe : f = (fun b ↦ ∑ i ∈ I, (c i:ℂ)*offsetMode σ (q i) b) := by
    funext b; simp only [f,endpointOffsetDensity,c,offsetMode,Complex.ofReal_sum,Complex.ofReal_mul]
  have hh (r : ℝ) : 𝓕 f r = ∑ i ∈ I, (c i:ℂ)*𝓕 (offsetMode σ (q i)) r := by
    rw [hfe, fourier_finite_sum _ _ (fun i _ ↦ hi i)]
    simp only [fourier_line_scale]
  have hg (r : ℝ) : (1+|r|)^(2*β)*‖𝓕 f r‖^2 ≤ (∑ i ∈ I, g i r)^2 := by
    have he : (1+|r|)^(2*β) = ((1+|r|)^β)^2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
    rw [he, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [hh]
    calc
      _ ≤ (1+|r|)^β * ∑ i ∈ I, ‖(c i:ℂ)*𝓕 (offsetMode σ (q i)) r‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi'
        have hci : 0 ≤ c i := by dsimp [c]; positivity
        simp only [g,spectralAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hci,
          Real.div_rpow (by positivity : 0 ≤ 1+|r|) (Nat.cast_nonneg _),c]
        ring
  have hcF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (show Integrable f by rw [hfe]; exact integrable_finsetSum _ (fun i _ ↦ hi i))
  have hcont : Continuous (fun r : ℝ ↦ (1+|r|)^(2*β)*‖𝓕 f r‖^2) :=
    (Continuous.rpow_const (by fun_prop) (fun r ↦ Or.inl (by positivity))).mul (hcF.norm.pow 2)
  have hint := hsum.1.mono' hcont.aestronglyMeasurable (.of_forall fun r ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hg r)
  exact ⟨hint,(integral_mono hint hsum.1 hg).trans hsum.2⟩

end ShallowSobolev
