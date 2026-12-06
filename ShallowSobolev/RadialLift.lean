module

public import ShallowSobolev.SphericalAverage
public import ShallowSobolev.OffsetFilter
public import ShallowSobolev.ProfileEnergy

/-! # Sobolev normalization of spherical synthesis

A compact univariate primitive supplies the extension. Its radial Fourier
density contains the inverse polar Jacobian. The extra offset differences
cancel this singularity at zero without changing any ridge value in the ball.
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform Set Metric
open scoped InnerProductSpace ENNReal Real

namespace ShallowSobolev

private def rayEnergy (h : ℕ) (s : ℝ) (A : ℝ → ℂ) (r : ℝ) :=
  (1+r^2)^s / r^h * ‖A r + A (-r)‖^2

private theorem radial_energy (h : ℕ) {s : ℝ} (hs : 0 ≤ s) {A : ℝ → ℂ}
    (hc : Continuous A) (hi : IntegrableOn (rayEnergy h s A) (Ioi 0)) :
    let G := radialSpectrum h A
    ∃ hm : MemLp G 2 volume,
      (globalNorm s (𝓕⁻ (hm.toLp G)))^2 = ENNReal.ofReal
        ((h+1:ℕ) * (volume : Measure (Space (h+1))).real (ball 0 1) * ∫ r in Ioi (0:ℝ), rayEnergy h s A r) := by
  let G := radialSpectrum h A
  let w (x : ℝ) := (1+x^2)^s * ‖(x^h)⁻¹ • (A x+A (-x))‖^2
  have he (r : ℝ) (hr : 0 < r) : r^h • w r = rayEnergy h s A r := by
    dsimp only [w,rayEnergy]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
    field_simp
  have hw : Integrable (fun ξ : Space (h+1) ↦ w ‖ξ‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (Space (h+1)))).mpr
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    exact hi.congr_fun (fun r hr ↦ (he r hr).symm) measurableSet_Ioi
  have hGm : Measurable G := by unfold G radialSpectrum; fun_prop
  have hm : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mpr
    apply hw.mono' (hGm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖G x‖^2‖ ≤ (1+‖x‖^2)^s * ‖G x‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) hs)
  refine ⟨hm,?_⟩
  let F := 𝓕⁻ (hm.toLp G)
  let W (x : Space (h+1)) := ((1+‖x‖^2)^(s/2) : ℝ) • G x
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hsq (x : Space (h+1)) : ‖W x‖^2 = w ‖x‖ := by
    change ‖((1+‖x‖^2)^(s/2):ℝ) • G x‖^2 = (1+‖x‖^2)^s * ‖G x‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,← Real.rpow_mul_natCast (by positivity)]
    congr 2; push_cast; ring
  have ha : globalNorm s F = eLpNorm W 2 volume := by
    unfold globalNorm
    apply eLpNorm_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    simp only [F,fourier_fourierInv_eq,hx,W]
  rw [ha,eLpNorm_two_sq hW.aestronglyMeasurable]
  simp only [hsq]
  have hw0 (x : Space (h+1)) : 0 ≤ w ‖x‖ := by dsimp [w]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hw (.of_forall hw0),integral_fun_norm_addHaar (volume : Measure (Space (h+1))) w]
  simp only [finrank_euclideanSpace_fin,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ (show r^h*w r = rayEnergy h s A r from he r hr))]
  congr 1; ring

private theorem filtered_ray_energy (h p : ℕ) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β)
    (he : 2*s=2*β+2*p+h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : ℝ → ℝ}, Continuous a → (∀ x, 1 < |x| → a x = 0) →
      let f (x : ℝ) : ℂ := a x
      let U (r : ℝ) := (1+|r|)^(2*β) * ‖𝓕 f r‖^2
      let A := 𝓕 (fun x ↦ (filteredOffset p h a x:ℂ))
      Integrable U → IntegrableOn (rayEnergy h s A) (Ioi 0) ∧
        (∫ r in Ioi (0:ℝ), rayEnergy h s A r) ≤ K * (∫ r, U r) := by
  obtain ⟨B,hB,H⟩ := filteredOffset_weight p h hs hβ he
  refine ⟨2*B,by positivity,fun {a} ha h0 ↦ ?_⟩
  let f (r : ℝ) : ℂ := a r
  let U (r : ℝ) := (1+|r|)^(2*β) * ‖𝓕 f r‖^2
  let g (x : ℝ) : ℂ := filteredOffset p h a x
  let A := 𝓕 g
  have hg := filteredOffset_fourier p h ha h0
  have hc : Continuous A := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    ((Complex.continuous_ofReal.comp hg.1).integrable_of_hasCompactSupport (hg.2.1.comp_left (g := Complex.ofRealCLM) rfl))
  dsimp only
  intro hu
  have hn : Integrable (fun r ↦ U (-r)) := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hu
  have hi := (hu.add hn).const_mul (2*B)
  have hbound (r : ℝ) (hr : 0 < r) : rayEnergy h s A r ≤ (2*B)*(U r+U (-r)) := by
    have hp := H a ha h0 r hr.ne'
    have hm := H a ha h0 (-r) (neg_ne_zero.mpr hr.ne')
    change (1+r^2)^s/|r|^h*‖A r‖^2 ≤ B*U r at hp
    change (1+(-r)^2)^s/|-r|^h*‖A (-r)‖^2 ≤ B*U (-r) at hm
    rw [abs_of_pos hr] at hp
    rw [neg_sq,abs_neg,abs_of_pos hr] at hm
    have hadd : ‖A r + A (-r)‖^2 ≤ 2*(‖A r‖^2+‖A (-r)‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans (by nlinarith [sq_nonneg (‖A r‖-‖A (-r)‖)])
    calc
      _ ≤ (1+r^2)^s/r^h*(2*(‖A r‖^2+‖A (-r)‖^2)) := mul_le_mul_of_nonneg_left hadd (by positivity)
      _ ≤ _ := by linarith only [hp,hm]
  have hh : IntegrableOn (rayEnergy h s A) (Ioi 0) := by
    apply hi.integrableOn.mono' (show AEStronglyMeasurable (rayEnergy h s A) (volume.restrict (Ioi 0)) by apply Measurable.aestronglyMeasurable; unfold rayEnergy; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hpos : 0 ≤ rayEnergy h s A r := by dsimp [rayEnergy]; positivity [hr.out]
    simpa only [Real.norm_eq_abs,abs_of_nonneg hpos,Pi.add_apply] using hbound r hr
  refine ⟨hh,(setIntegral_mono_on hh hi.integrableOn measurableSet_Ioi hbound).trans_eq ?_⟩
  change (∫ r in Ioi (0:ℝ), (2*B)*(U r+U (-r))) = _
  rw [integral_const_mul,integral_add hu.integrableOn hn.integrableOn,integral_comp_neg_Ioi,neg_zero,← compl_Ioi,
    integral_add_compl measurableSet_Ioi hu]

/-- An actual whole-space extension of the normalized ridge synthesis. Its
Sobolev cost is controlled by the offset density's Fourier energy at β. -/
theorem radial_synthesis_extension (h k : ℕ) (hk : 1 ≤ k) {s β : ℝ}
    (hs : 0 ≤ s) (hβ : 0 ≤ β) (he : 2*s=2*β+2*(k+1:ℕ)+h) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : ℝ → ℝ}, Continuous a → (∀ x, 1 < |x| → a x = 0) →
      let U (r : ℝ) := (1+|r|)^(2*β)*‖𝓕 (fun x ↦ (a x:ℂ)) r‖^2
      Integrable U → ∃ Z : Target (h+1), ∃ F : Extension (h+1), Extends F Z ∧
        ((globalNorm s F)^2 ≤ ENNReal.ofReal (K*∫ r, U r)) ∧
        Z =ᵐ[ballVolume (h+1)] fun x ↦ (k.factorial:ℝ)⁻¹ *
          ∫ u : UnitNormal h, (∫ b in (-1:ℝ)..⟪x,u.val⟫_ℝ,(⟪x,u.val⟫_ℝ-b)^k*a b)
            ∂(volume : Measure (Space (h+1))).toSphere := by
  obtain ⟨B,hB,H⟩ := filtered_ray_energy h (k+1) hs hβ he
  let V := (volume : Measure (Space (h+1))).real (ball 0 1)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  let D := ((h+1:ℕ):ℝ)*V
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*B+1,by positivity,fun {a} ha h0 hu ↦ ?_⟩
  let g := filteredOffset (k+1) h a
  let z (r : ℝ) : ℂ := g r
  let A := 𝓕 z
  let U (r : ℝ) := (1+|r|)^(2*β)*‖𝓕 (fun x ↦ (a x:ℂ)) r‖^2
  have hg := filteredOffset_fourier (k+1) h ha h0
  have hz : Continuous z := Complex.continuous_ofReal.comp hg.1
  have hzi : Integrable z := hz.integrable_of_hasCompactSupport (hg.2.1.comp_left (g := Complex.ofRealCLM) rfl)
  have hAi : Integrable A := filteredOffset_fourier_integrable ha h0 (by omega : 2 ≤ k+1) h
  have hAc : Continuous A := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hzi
  have hrec : 𝓕⁻ A = z := hz.fourierInv_fourier_eq hzi hAi
  let G := radialSpectrum h A
  obtain ⟨hi,he'⟩ := H ha h0 hu
  obtain ⟨hm,hn⟩ := radial_energy h hs hAc hi
  let F : Extension (h+1) := 𝓕⁻ (hm.toLp G)
  have hG := radialSpectrum_integrable h hAi
  have hGinv : Continuous (𝓕⁻ G) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hG
  let Z := realBallTest hGinv
  have hZ : (Z : Space (h+1) → ℝ) =ᵐ[ballVolume (h+1)] fun x ↦ (𝓕⁻ G x).re := MemLp.coeFn_toLp _
  have hF : (F : Space (h+1) → ℂ) =ᵐ[volume] 𝓕⁻ G := fourierInv_L2_eq_integral_ae hG hm
  have hid (x : Space (h+1)) : 𝓕⁻ G x = Complex.ofReal (∫ u : UnitNormal h, g ⟪x,u.val⟫_ℝ ∂(volume : Measure (Space (h+1))).toSphere) := by
    rw [radialSpectrum_inverse h hAi hAc x,hrec]
    exact integral_complex_ofReal
  refine ⟨Z,F,⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [hF] with x hx using by rw [hx,hid]; rfl
  · filter_upwards [hZ,ae_restrict_of_ae (s := ball 0 1) hF] with x hx hy using by rw [hx,hy]
  · rw [hn]
    apply ENNReal.ofReal_le_ofReal
    change D*_ ≤ (D*B+1)*(∫ r, U r)
    have hI : 0 ≤ ∫ r, U r := integral_nonneg (fun r ↦ by dsimp [U]; positivity)
    nlinarith only [mul_le_mul_of_nonneg_left he' hD,hI]
  · filter_upwards [hZ,ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxin
    rw [hx,hid,Complex.ofReal_re,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun u ↦ ?_
    have hab : |⟪x,u.val⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm x u.val).trans (by
      rw [mem_sphere_zero_iff_norm.mp u.property,mul_one]; exact (mem_ball_zero_iff.mp hxin).le)
    dsimp only
    rw [← filteredOffset_on_interval ha h0 k h _ hab,inv_mul_cancel_left₀ (by positivity : (k.factorial:ℝ) ≠ 0)]

end ShallowSobolev
