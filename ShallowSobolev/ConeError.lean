module

public import ShallowSobolev.TargetVariation

/-! # Fourier comparison for a target and an arbitrary width network

The low-error term acts on one spatial test for the full cone polynomial.
Off the cone, each Fourier coefficient is estimated using the atomic
interpolation bound and the uniform variation of the radial density.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real InnerProductSpace Classical

namespace ShallowSobolev

def realFourierMode {d : ℕ} (v : Fin d → ℤ) (a : ℂ) : C(UnitAddTorus (Fin d),ℝ) :=
  ⟨fun x ↦ (a*mFourier v x).re,Complex.continuous_re.comp (continuous_const.mul (mFourier v).continuous)⟩

def realPolynomial {d : ℕ} (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d),ℝ) := ∑ v ∈ S, realFourierMode v (a v)

theorem realPolynomial_apply {d : ℕ} (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) : realPolynomial S a x=(torusPolynomial S a x).re := by
  simp only [realPolynomial,ContinuousMap.sum_apply,torusPolynomial_apply,Complex.re_sum,realFourierMode,ContinuousMap.coe_mk]

private theorem signedOrbitAverage_sum {d : ℕ} {ι : Type*} (p : ℕ) (S : Finset ι)
    (f : ι → C(UnitAddTorus (Fin d),ℝ)) (x : UnitAddTorus (Fin d)) :
    signedOrbitAverage p ⇑(∑ i ∈ S, f i) x=∑ i ∈ S, signedOrbitAverage p (f i) x := by
  simp only [signedOrbitAverage,ContinuousMap.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

private theorem net_response_sum {h n k L : ℕ} {ι : Type*} (G : Network (h+1) n)
    (S : Finset ι) (f : ι → C(UnitAddTorus (Fin (h+1)),ℝ)) :
    networkTorusResponse k L G ⇑(∑ i ∈ S, f i)=∑ i ∈ S, networkTorusResponse k L G (f i) := by
  classical
  unfold networkTorusResponse Network.ridgeFunctional
  rw [sum_comm]; apply sum_congr rfl; intro j _
  by_cases h : (G j).weight≠0 ∧ |(G j).offset|<1
  · simp only [ite_eq_left h,signedOrbitAverage_sum,Finset.mul_sum]
  · simp only [ite_eq_right h,sum_const_zero]

private theorem target_response_sum {h k L : ℕ} {ι : Type*} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (S : Finset ι) (f : ι → C(UnitAddTorus (Fin (h+1)),ℝ)) :
    targetTorusResponse k L I q c ⇑(∑ i ∈ S, f i)=∑ i ∈ S, targetTorusResponse k L I q c (f i) := by
  let W (t : criticalParameters h) := c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2
  let A (t : criticalParameters h) := coneRidgeWindow k L t.1 t.2
  have hW : Continuous W := continuous_const.mul ((criticalDensity_continuous ..).comp continuous_snd)
  have hA : Continuous A := by
    unfold A coneRidgeWindow lastAngularWindow
    have hl : Continuous (fun t : criticalParameters h ↦ (t.1.val (Fin.last h))^2) :=
      ((((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).comp continuous_fst).pow 2)
    exact hl.mul (continuous_const.mul ((continuous_positivePower (show 0≤(L:ℝ)+1/2 by positivity)).comp (continuous_const.sub (continuous_snd.pow 2))))
  simp only [targetTorusResponse,signedOrbitAverage_sum,Finset.mul_sum]
  apply integral_finsetSum
  intro i _
  exact parameter_integrable (hW.mul (hA.mul ((signedOrbitAverage_continuous (f i).continuous).comp (continuous_parameter_angles h))))

/-- The full cone error bound for arbitrary finite test spectra. The explicit
factor in the sum over the complement uses the count of reflected nodes.
No spatial extension or dual-test hypothesis occurs in the estimate. -/
theorem finite_cone_error_split (h k N : ℕ) (hh : 1≤h) (hk : 1≤k)
    (hL : (h:ℝ)/2+(k+1:ℕ)<(criticalWindow (h+1) k:ℝ)+1/2)
    (hpL : k+1≤criticalWindow (h+1) k) (hNL : N≤criticalWindow (h+1) k) (hN : 2*(k+1)+h+1≤2*N) :
    let L := criticalWindow (h+1) k
    let M := 2*(k+1)+h
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ),
      I.Nonempty → (∀ i ∈ I, 1≤q i) → (∀ i ∈ I, ∀ j ∈ I, i<j → 2*q i≤q j) →
      ∀ (F : Target (h+1)), (∀ z, ⟪F,z⟫_ℝ=criticalResponse k I q c z) →
      ∀ {n : ℕ} (G : Network (h+1) n) (S : Finset (Fin (h+1) → ℤ)) (a : (Fin (h+1) → ℤ) → ℂ),
      let good := S.filter (inTestCone L)
      let bad := S \ good
      |targetTorusResponse k L I q c (realPolynomial S a)-networkTorusResponse k L G (realPolynomial S a)| ≤
        ‖F-G.toLp k‖*Real.sqrt (C*∑ v ∈ good, (1+((v (Fin.last h)).natAbs:ℝ))^M*‖a v‖^2) +
        ∑ v ∈ bad, (2 * |c| * (criticalParameterMeasure h).real univ +
          Real.sqrt (D*‖G.toLp k‖^2*((((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)^M)))*‖a v‖ := by
  classical
  let L := criticalWindow (h+1) k
  let M := 2*(k+1)+h
  obtain ⟨C,hC,HC⟩ := cone_test h k L N hk hL hpL hNL hN
  obtain ⟨D,hD,HD⟩ := network_character_bound h k L N hk hL hpL hNL hN
  refine ⟨C,D,hC,hD,?_⟩
  intro I q c hI hq hsep F hF n G S a
  let good := S.filter (inTestCone L)
  let bad := S \ good
  let ν (v : C(UnitAddTorus (Fin (h+1)),ℝ)) := targetTorusResponse k L I q c v
  let μ (v : C(UnitAddTorus (Fin (h+1)),ℝ)) := networkTorusResponse k L G v
  let E (v : C(UnitAddTorus (Fin (h+1)),ℝ)) := ν v-μ v
  let term (v : Fin (h+1) → ℤ) := realFourierMode v (a v)
  have hsum (T : Finset (Fin (h+1) → ℤ)) : E (realPolynomial T a)=∑ v ∈ T, E (term v) := by
    dsimp only [E,ν,μ,realPolynomial,term]
    rw [target_response_sum,net_response_sum,sum_sub_distrib]
  have he : E (realPolynomial S a)=E (realPolynomial good a)+∑ v ∈ bad, E (term v) := by
    rw [hsum,hsum]
    exact (sum_sdiff (f := fun v ↦ E (term v)) (show good⊆S from filter_subset _ _)).symm.trans (add_comm ..)
  obtain ⟨z,hz,ht⟩ := HC good a (fun v hv ↦ (mem_filter.mp hv).2)
  have hh' : IsConeTest k L (signedOrbitAverage (k+1) (realPolynomial good a)) z := by
    rw [show (⇑(realPolynomial good a))=(fun x ↦ (torusPolynomial good a x).re) from funext (realPolynomial_apply good a)]
    exact ht
  have he' : E (realPolynomial good a)=⟪F-G.toLp k,z⟫_ℝ := by
    rw [inner_sub_left,hF,targetTorusResponse_eq I q c hh',networkTorusResponse_eq G hh']
  let B (v : Fin (h+1) → ℤ) := D*‖G.toLp k‖^2*((((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)^M)
  dsimp only
  change |E (realPolynomial S a)| ≤ _
  rw [he,he']
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hz) (norm_nonneg _)))
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro v _
  have hv (x : UnitAddTorus (Fin (h+1))) : |term v x|≤‖a v‖ := by
    apply (Complex.abs_re_le_norm _).trans_eq
    simp [mFourier,fourier_apply,norm_prod]
  have hν := bounded_target_response hh hk I q hI hq hsep c (term v) hv
  have hμ := Real.le_sqrt_of_sq_le (HD G v (a v))
  rw [Real.sqrt_mul (show 0≤B v by dsimp [B]; positivity),Real.sqrt_sq (norm_nonneg _)] at hμ
  apply (abs_sub ..).trans ((add_le_add hν hμ).trans_eq ?_)
  dsimp only [B]; ring

end ShallowSobolev
