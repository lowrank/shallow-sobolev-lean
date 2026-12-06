module

public import ShallowSobolev.PacketGeometry
public import ShallowSobolev.GridDecay

/-! # Weighted leakage estimates for a single tilted Fourier packet

For low offsets one uses the small Fourier coefficient of the local
interpolant. Off the cone at high offsets, additional angular derivatives
give any prescribed power of the angular-to-offset scale ratio.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset FourierTransform UnitAddTorus
open scoped Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

private theorem absorb_packet_weight {w y A B H X C : ℝ} (hw : 0<w) (hy : 0≤y)
    (hA : 0≤A) (hB : 0≤B) (hH : 0<H) (hX : 0≤X) (hw' : w≤A*y) (hH' : H≤B*y)
    (t e u : ℕ) (hdecay : y^(t+e+u)*X≤C) :
    w^t*X≤(A^(t+e)*(B/H)^u*C)*(w^e)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hw _),div_pow]
  have he : A^(t+e)*(B^u/H^u)*C=(A^(t+e)*B^u*C)/H^u := by ring
  rw [he,le_div_iff₀ (pow_pos hH _)]
  calc
    _ = (w^(t+e)*H^u)*X := by rw [pow_add]; ring
    _ ≤ ((A*y)^(t+e)*(B*y)^u)*X := by gcongr
    _ = (A^(t+e)*B^u)*(y^(t+e+u)*X) := by rw [pow_add y (t+e) u,mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)

private theorem weighted_packet_sum {h : ℕ} (S : Finset (Fin (h+1) → ℤ)) (w : (Fin (h+1) → ℤ) → ℝ)
    {Z : ℝ} (hZ : 0≤Z) (H : ∀ v ∈ S, w v≤Z*((1+modeMass v)^(2*(h+1)))⁻¹) :
    (∑ v ∈ S, w v)≤Z*(((3:ℝ)^(h+1))^2*4^(h+1)) := by
  apply (sum_le_sum H).trans
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (packet_lattice_envelope _ S) hZ

theorem high_packet_leakage {h : ℕ} (t u L : ℕ) (A : 𝓢(Space h,ℂ)) (hs : tsupport A ⊆ physicalCube h 1)
    (B : C(UnitAddCircle,ℂ)) (a₀ : Fin h → ℤ) (q l : ℤ) (ζ : Space h) (hζ : (∑ i, |ζ i|)≤1/32)
    (ha : 50*modeMass a₀≤|(q:ℝ)|) {K H C b : ℝ} (hK : 1≤K) (hH : 0<H) (hC : 0≤C) (hb : 0≤b)
    (hdecay : ∀ ξ, (1+‖ξ‖/K)^(t+2*(h+1)+u)*‖𝓕 A ξ‖≤C)
    (S : Finset (Fin (h+1) → ℤ)) (hS : ∀ v ∈ S, ¬inTestCone L v)
    (hB : ∀ v ∈ S, let m := v (Fin.last h)
      ‖fourierCoeff B (m-q-l)‖≤b ∧ (fourierCoeff B (m-q-l)≠0 →
        H≤|(m:ℝ)| ∧ |(q:ℝ)|≤2*|(m:ℝ)| ∧ 4*(4+2*(L:ℝ))≤|(m:ℝ)|)) :
    let c := 8*((h+1:ℕ):ℝ)*K
    (∑ v ∈ S, (1+modeMass v)^t*‖mFourierCoeff (cellPacket A B a₀ q l ζ) v‖) ≤
      (b*(c^(t+2*(h+1))*(c/H)^u*C))*(((3:ℝ)^(h+1))^2*4^(h+1)) := by
  let c := 8*((h+1:ℕ):ℝ)*K
  have hK' := zero_lt_one.trans_le hK
  have hc : 0≤c := by dsimp [c]; positivity
  apply weighted_packet_sum S _ (by positivity)
  intro v hv
  let m := v (Fin.last h)
  let ξ := packetShift v a₀ q ζ
  let w := 1+modeMass v
  let y := 1+‖ξ‖/K
  have hw : 0<w := by dsimp [w]; linarith [modeMass_nonneg v]
  have hy : 0≤y := by dsimp [y]; positivity
  rw [cellPacket_coefficient A hs,norm_mul]
  change w^t*(‖fourierCoeff B (m-q-l)‖*‖𝓕 A ξ‖)≤_
  by_cases hf : fourierCoeff B (m-q-l)=0
  · rw [hf,norm_zero,zero_mul,mul_zero]; positivity
  obtain ⟨hm,hq,hm'⟩ := (hB v hv).2 hf
  have hw' : w≤c*y := by
    apply (high_packet_geometry L v a₀ q ζ hζ ha hq hm' (hS v hv)).trans
    change 8*((h+1:ℕ):ℝ)*‖ξ‖≤(8*((h+1:ℕ):ℝ)*K)*(1+‖ξ‖/K)
    rw [mul_assoc (8*((h+1:ℕ):ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,mul_one,mul_div_cancel₀ _ hK'.ne']; linarith
  have hmw : |(m:ℝ)|≤w := by dsimp [w]; rw [modeMass_angleOffset]; linarith [modeMass_nonneg (fun i : Fin h ↦ v i.castSucc)]
  have hh := absorb_packet_weight hw hy hc hc hH (norm_nonneg _) hw' (hm.trans (hmw.trans hw')) t (2*(h+1)) u (hdecay ξ)
  calc
    _ = ‖fourierCoeff B (m-q-l)‖*(w^t*‖𝓕 A ξ‖) := by ring
    _ ≤ b*((c^(t+2*(h+1))*(c/H)^u*C)*(w^(2*(h+1)))⁻¹) :=
      mul_le_mul (hB v hv).1 hh (mul_nonneg (pow_nonneg hw.le _) (norm_nonneg _)) hb
    _ = _ := by dsimp only [w,c]; ring

theorem low_packet_leakage {h : ℕ} (t : ℕ) (A : 𝓢(Space h,ℂ)) (hs : tsupport A ⊆ physicalCube h 1)
    (B : C(UnitAddCircle,ℂ)) (a₀ : Fin h → ℤ) (q l : ℤ) (ζ : Space h) (hζ : (∑ i, |ζ i|)≤1/32)
    {K H C b : ℝ} (hK : 1≤K) (hH : 1≤H) (hC : 0≤C) (hb : 0≤b)
    (ha : modeMass a₀≤H) (hq : |(q:ℝ)|≤2*H)
    (hdecay : ∀ ξ, (1+‖ξ‖/K)^(t+2*(h+1))*‖𝓕 A ξ‖≤C)
    (S : Finset (Fin (h+1) → ℤ)) (hS : ∀ v ∈ S, |(v (Fin.last h):ℝ)|≤H)
    (hB : ∀ v ∈ S, ‖fourierCoeff B (v (Fin.last h)-q-l)‖≤b) :
    let c := 8*((h+1:ℕ):ℝ)*(H+K)
    (∑ v ∈ S, (1+modeMass v)^t*‖mFourierCoeff (cellPacket A B a₀ q l ζ) v‖) ≤
      (b*(c^(t+2*(h+1))*C))*(((3:ℝ)^(h+1))^2*4^(h+1)) := by
  let c := 8*((h+1:ℕ):ℝ)*(H+K)
  have hK' := zero_lt_one.trans_le hK
  have hc : 0≤c := by dsimp [c]; positivity
  apply weighted_packet_sum S _ (by positivity)
  intro v hv
  let ξ := packetShift v a₀ q ζ
  let w := 1+modeMass v
  let y := 1+‖ξ‖/K
  have hw : 0<w := by dsimp [w]; linarith [modeMass_nonneg v]
  have hy : 1≤y := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hK'.le)
  have hh := absorb_packet_weight hw (zero_le_one.trans hy) hc zero_le_one zero_lt_one
    (norm_nonneg (𝓕 A ξ)) (low_packet_geometry v a₀ q ζ hζ hH hK ha hq (hS v hv))
    (show (1:ℝ)≤1*y by simpa using hy) t (2*(h+1)) 0 (by simpa only [Nat.add_zero] using hdecay ξ)
  simp only [pow_zero,mul_one] at hh
  rw [cellPacket_coefficient A hs,norm_mul]
  change w^t*(‖fourierCoeff B (v (Fin.last h)-q-l)‖*‖𝓕 A ξ‖)≤_
  calc
    _ = ‖fourierCoeff B (v (Fin.last h)-q-l)‖*(w^t*‖𝓕 A ξ‖) := by ring
    _ ≤ b*((c^(t+2*(h+1))*C)*(w^(2*(h+1)))⁻¹) :=
      mul_le_mul (hB v hv) hh (mul_nonneg (pow_nonneg hw.le _) (norm_nonneg _)) hb
    _ = _ := by dsimp only [w,c]; ring

end ShallowSobolev
