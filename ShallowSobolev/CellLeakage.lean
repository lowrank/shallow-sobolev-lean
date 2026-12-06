module

public import ShallowSobolev.MaskLeakage

/-! # Fourier leakage for interpolated offset cells

Both estimates hold for the same angular window, mask, and local kernel.
At low frequencies the gain comes from its offset moments. At high
frequencies outside the cone it comes from the tilt and angular decay.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus FourierTransform
open scoped Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

theorem corrected_cell_leakage (h t u : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q], 3≤K →
    ∀ (F : Finset (GridCell h K (D*Q))) (L q R : ℕ), 0<q → 4*q≤D → ∀ (H b : ℝ), 1≤H → 0≤b →
    (q:ℝ)≤H → 4*(4+2*(L:ℝ))≤H → ∀ (z : ZMod Q) (i : Fin h → ZMod K) (B : C(UnitAddCircle,ℂ)),
    (∀ m : ℤ, ‖fourierCoeff B m‖≤b*min 1 ((|-2*Real.pi*m|/((D*Q:ℕ):ℝ))^R)) →
    ∀ ζ : Space h, (∑ j, |ζ j|)≤1/32 → ∀ T : Finset (Fin (h+1) → ℤ),
    let d := h+1
    let size := ((2*q+1:ℕ):ℝ)^d
    let sum := ∑ v ∈ T, (1+modeMass v)^t*‖mFourierCoeff (maskedPacket (cellAngular i) B (maskWindow F q R z) q ζ) v‖
    ((∀ v ∈ T, |(v (Fin.last h):ℝ)|≤H) → sum≤size*C*b*(H+K)^(t+2*d)*(8*Real.pi*H/((D*Q:ℕ):ℝ))^R) ∧
    ((∀ v ∈ T, ¬inTestCone L v ∧ H≤|(v (Fin.last h):ℝ)|) → sum≤size*C*b*(K:ℝ)^(t+2*d)*((K:ℝ)/H)^u) := by
  let d := h+1
  let c := 8*(d:ℝ)
  let e := (((3:ℝ)^d)^2*4^d)
  let s := t+2*d
  obtain ⟨A,hA,HA⟩ := chartCell_decay h s
  obtain ⟨A',hA',HA'⟩ := chartCell_decay h (s+u)
  let C₁ := c^s*A*e
  let C₂ := c^s*c^u*A'*e
  have hc : 0≤c := by dsimp [c]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0≤C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro K D Q _ _ _ hK F L q R hq hD H b hH hb hqH hLH z i B hB ζ hζ T
  let V : ℝ := (D*Q:ℕ)
  let m (v : Fin (h+1) → ℤ) := v (Fin.last h)
  have hV : 0<V := by change (0:ℝ)<((D*Q:ℕ):ℝ); exact_mod_cast Nat.mul_pos (NeZero.pos D) (NeZero.pos Q)
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hk : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hH' := zero_lt_one.trans_le hH
  have hs : tsupport (chartCellSchwartz i) ⊆ physicalCube h 1 := (chartCell_support i).trans (chartCutoff_cube h)
  let size := ((2*q+1:ℕ):ℝ)^d
  let wgt := (8*Real.pi*H/V)^R
  have hwgt : 0≤wgt := by dsimp [wgt]; positivity
  constructor
  · intro hl
    let Z := b*wgt*((c*(H+K))^s*A)*e
    have hZ : 0≤Z := by dsimp [Z]; positivity
    apply (projected_packet_sum F q R t hq hD z (cellAngular i) (chartCellSchwartz i)
      (cellAngular_chart i) (cellAngular_zero i) B ζ T hZ ?_).trans
    · change size*Z≤size*(C₁+C₂)*b*(H+K)^s*wgt
      calc
        _ = size*C₁*b*(H+K)^s*wgt := by dsimp only [Z,C₁]; rw [mul_pow]; ring
        _ ≤ _ := by gcongr; linarith
    intro w hw
    have ⟨ha,hℓ⟩ := split_mode_bound hw
    have hw' : modeMass (fun j : Fin h ↦ w j.castSucc)≤H := by linarith [modeMass_nonneg (fun j : Fin h ↦ w j.castSucc)]
    have hq' : |((q:ℤ):ℝ)|≤2*H := by simp only [Int.cast_natCast,abs_of_pos hqr]; linarith
    apply low_packet_leakage t _ hs B _ _ _ ζ hζ hk hH hA (mul_nonneg hb hwgt) hw' hq' (HA hK i) T hl
    intro v hv
    let n : ℤ := m v-q-w (Fin.last h)
    apply (hB n).trans
    apply mul_le_mul_of_nonneg_left _ hb
    apply (min_le_right ..).trans
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ hV.le
    have hn : |(n:ℝ)|≤4*H := by
      dsimp only [n]; push_cast
      linarith [abs_sub ((m v:ℝ)-q) (w (Fin.last h):ℝ),abs_sub (m v:ℝ) (q:ℝ),
        hl v hv,abs_of_pos hqr,abs_nonneg (w (Fin.last h):ℝ)]
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
  · intro hh
    let Z := b*((c*K)^s*((c*K)/H)^u*A')*e
    have hZ : 0≤Z := by dsimp [Z]; positivity
    apply (projected_packet_sum F q R t hq hD z (cellAngular i) (chartCellSchwartz i)
      (cellAngular_chart i) (cellAngular_zero i) B ζ T hZ ?_).trans
    · change size*Z≤size*(C₁+C₂)*b*(K:ℝ)^s*((K:ℝ)/H)^u
      calc
        _ = size*C₂*b*(K:ℝ)^s*((K:ℝ)/H)^u := by dsimp only [Z,C₂]; rw [mul_div_assoc,mul_pow,mul_pow]; ring
        _ ≤ _ := by gcongr; linarith
    intro w hw
    have H' := high_packet_leakage t u L _ hs B (fun j ↦ w j.castSucc) (q:ℤ) (w (Fin.last h)) ζ hζ
      (by simpa only [Int.cast_natCast,abs_of_pos hqr] using (split_mode_bound hw).1) hk hH' hA' hb
      (HA' hK i) T (fun v hv ↦ (hh v hv).1) (fun v hv ↦ ?_)
    · exact H'
    have hm := (hh v hv).2
    refine ⟨(hB _).trans (mul_le_of_le_one_right hb (min_le_left ..)),fun _ ↦ ⟨hm,?_,hLH.trans hm⟩⟩
    simp only [Int.cast_natCast,abs_of_pos hqr]; linarith

end ShallowSobolev
