module

public import ShallowSobolev.AtomicInterpolation
public import ShallowSobolev.ConeTest
public import ShallowSobolev.MixturePairing

/-! # The torus functionals of the target and of an unrestricted network

The signed average is taken after multiplying the test by its Fourier
coefficient. This formulation keeps the original real spatial pairing.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus Set
open scoped InnerProductSpace Real

namespace ShallowSobolev

def networkTorusResponse {h n : ℕ} (k L : ℕ) (G : Network (h+1) n)
    (v : UnitAddTorus (Fin (h+1)) → ℝ) : ℝ :=
  G.ridgeFunctional k (fun u b ↦ (u (Fin.last h))^2*
    ((-1:ℝ)^(k+1)*k.factorial*positivePower (L+1/2) (1-b^2))*
      signedOrbitAverage (k+1) v (nodeAngles u b))

def targetTorusResponse {h : ℕ} (k L : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    (v : UnitAddTorus (Fin (h+1)) → ℝ) : ℝ :=
  ∫ t : criticalParameters h, (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
    (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) v (nodeAngles t.1.val t.2))
      ∂criticalParameterMeasure h

theorem networkTorusResponse_eq {h n k L : ℕ} (G : Network (h+1) n)
    {v : UnitAddTorus (Fin (h+1)) → ℝ} {z : Target (h+1)}
    (hz : IsConeTest k L (signedOrbitAverage (k+1) v) z) :
    ⟪G.toLp k,z⟫_ℝ=networkTorusResponse k L G v := by
  apply network_ridge_pairing G k z _ hz.1
  intro i hw hb
  have hn : (G i).normal ∈ UnitNormal h := mem_sphere_zero_iff_norm.mpr
    (by simp [Neuron.normal,norm_smul,(norm_pos_iff.mpr hw).ne'])
  exact hz.2 ⟨_,hn⟩ _ hb.le

theorem targetTorusResponse_eq {h k L : ℕ} (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ)
    {v : UnitAddTorus (Fin (h+1)) → ℝ} {z : Target (h+1)}
    (hz : IsConeTest k L (signedOrbitAverage (k+1) v) z) :
    criticalResponse k I q c z=targetTorusResponse k L I q c v := by
  apply integral_congr_ae
  have hmem : ∀ᵐ t : criticalParameters h ∂criticalParameterMeasure h, t.2∈Ioc (-1:ℝ) 1 :=
    (quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  filter_upwards [hmem] with t ht
  rw [hz.2 t.1 _ (abs_le.mpr ⟨ht.1.le,ht.2⟩)]

theorem signedOrbitAverage_congr_nodes {d : ℕ} (p : ℕ) (u : Space d) (b : ℝ)
    {v w : UnitAddTorus (Fin d) → ℝ} (H : ∀ j, v (hyperplaneNodes u b j)=w (hyperplaneNodes u b j)) :
    signedOrbitAverage p v (nodeAngles u b)=signedOrbitAverage p w (nodeAngles u b) := by
  have he := signedOrbitAverage_zero_of_nodes p u b (v-w) (fun j ↦ sub_eq_zero.mpr (H j))
  apply sub_eq_zero.mp
  simpa only [signedOrbitAverage,Pi.sub_apply,smul_sub,sum_sub_distrib] using he

theorem networkTorusResponse_congr {h n : ℕ} (k L : ℕ) (G : Network (h+1) n)
    {v w : UnitAddTorus (Fin (h+1)) → ℝ} (H : ∀ j, v (networkNodes G j)=w (networkNodes G j)) :
    networkTorusResponse k L G v=networkTorusResponse k L G w := by
  unfold networkTorusResponse Network.ridgeFunctional
  apply sum_congr rfl; intro i _
  have he := signedOrbitAverage_congr_nodes (k+1) (G i).normal (G i).offset (v := v) (w := w)
    (fun j ↦ by simpa only [networkNodes,Equiv.symm_apply_apply] using H (finProdFinEquiv (j,i)))
  simp only [he]

theorem torusPolynomial_scale {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (a : ℂ) (x : UnitAddTorus (Fin d)) :
    torusPolynomial S (fun n ↦ a*c n) x = a*torusPolynomial S c x := by
  simp only [torusPolynomial_apply,Finset.mul_sum,mul_assoc]

/-- Uniform control of every frequency of a signed atomic network. The
number of reflected nodes and the original frequency enter the norm
estimate, while the individual output coefficients are unrestricted. -/
theorem network_character_bound (h k L N : ℕ) (hk : 1≤k) (hL : (h:ℝ)/2+(k+1:ℕ)<L+1/2)
    (hpL : k+1≤L) (hNL : N≤L) (hN : 2*(k+1)+h+1≤2*N) :
    let M := 2*(k+1)+h
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (G : Network (h+1) n) (v : Fin (h+1) → ℤ) (a : ℂ),
      |networkTorusResponse k L G (fun x ↦ (a*mFourier v x).re)|^2 ≤
        C*‖G.toLp k‖^2*((((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)^M)*‖a‖^2 := by
  let M := 2*(k+1)+h
  obtain ⟨C,hC,H⟩ := cone_test h k L N hk hL hpL hNL hN
  refine ⟨C,hC,?_⟩
  intro n G v a
  obtain ⟨S,c,hs,he,hv⟩ := atomic_cone_interpolation L v (networkNodes G)
  let T : ℕ := (2*(2^(h+2)*n)+3)*coneStride L v
  obtain ⟨z,hz,ht⟩ := H S (fun n ↦ a*c n) (fun n hn ↦ (hs n hn).1)
  have hE : ∑ n ∈ S, (1+((n (Fin.last h)).natAbs:ℝ))^M*‖a*c n‖^2 ≤ (T:ℝ)^M*‖a‖^2 := by
    calc
      _ ≤ ((T:ℝ)^M*‖a‖^2)*∑ n ∈ S, ‖c n‖^2 := by
        rw [Finset.mul_sum]; apply sum_le_sum; intro n hn
        rw [norm_mul,mul_pow,← mul_assoc]
        gcongr
        exact_mod_cast (hs n hn).2
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he
  let f (x : UnitAddTorus (Fin (h+1))) := (torusPolynomial S (fun n ↦ a*c n) x).re
  have hraw := networkTorusResponse_eq G (v := f) ht
  have hsame := networkTorusResponse_congr k L G (v := f) (w := fun x ↦ (a*mFourier v x).re)
    (fun j ↦ by simp only [f,torusPolynomial_scale,hv j])
  rw [← hsame,← hraw]
  have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (G.toLp k) z) 2
  rw [mul_pow] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hE hC.le))
    (sq_nonneg _)).trans_eq (by ring))

end ShallowSobolev
