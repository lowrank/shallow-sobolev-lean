module

public import ShallowSobolev.MaskedPacket

/-! # Leakage of one corrected cell and one grouped main window

The number of heavy constraints enters only through the bounded polynomial
spectrum. Grouped windows have no low offset modes. Corrected cells gain
arbitrary powers at low offsets from their zero moments.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus FourierTransform
open scoped Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

theorem projected_packet_sum {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (H : Finset (GridCell h K (D*Q))) (q R t : ℕ) (hq : 0<q) (hD : 4*q≤D) (z : ZMod Q)
    (A : C(UnitAddTorus (Fin h),ℂ)) (f : 𝓢(Space h,ℂ)) (hf : ∀ θ, A θ=f (fromTorus 1 θ))
    (hz : ∀ θ, angularCutoff h θ=0 → A θ=0) (B : C(UnitAddCircle,ℂ)) (ζ : Space h)
    (T : Finset (Fin (h+1) → ℤ)) {E : ℝ} (hE : 0≤E)
    (H₀ : ∀ w : Fin (h+1) → ℤ, 50*modeMass w≤q →
      (∑ v ∈ T, (1+modeMass v)^t*‖mFourierCoeff (cellPacket f B (fun i ↦ w i.castSucc) (q:ℤ) (w (Fin.last h)) ζ) v‖)≤E) :
    (∑ v ∈ T, (1+modeMass v)^t*‖mFourierCoeff (maskedPacket A B (maskWindow H q R z) q ζ) v‖)≤
      ((2*q+1:ℕ):ℝ)^(h+1)*E := by
  obtain ⟨S,a,he,hcard,ha⟩ := maskWindow_spectrum H q R hq hD z
  let c (w v : Fin (h+1) → ℤ) := mFourierCoeff (cellPacket f B (fun i ↦ w i.castSucc) q (w (Fin.last h)) ζ) v
  simp_rw [he,maskedPacket_expansion A f hf hz]
  calc
    _ ≤ ∑ v ∈ T, ∑ w ∈ S, (1+modeMass v)^t*‖c w v‖ := by
      apply sum_le_sum; intro v _
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith [modeMass_nonneg v]) _)
      apply (norm_sum_le ..).trans
      apply sum_le_sum; intro w hw; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha w hw).2
    _ ≤ ∑ _ ∈ S, E := by rw [sum_comm]; exact sum_le_sum fun w hw ↦ H₀ w (ha w hw).1
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE

theorem split_mode_bound {h : ℕ} {q : ℕ} {w : Fin (h+1) → ℤ} (hw : 50*modeMass w≤q) :
    50*modeMass (fun i : Fin h ↦ w i.castSucc)≤q ∧ 50*|(w (Fin.last h):ℝ)|≤q := by
  rw [modeMass_angleOffset] at hw
  constructor <;> linarith [modeMass_nonneg (fun i : Fin h ↦ w i.castSucc),abs_nonneg (w (Fin.last h):ℝ)]

theorem grouped_offset_separation {q D : ℕ} (hD : 4*q≤D) {m l : ℤ} (hl : 50*|(l:ℝ)|≤q)
    (hm : (D:ℤ)∣m-q-l) : 49*(q:ℝ)≤50*|(m:ℝ)| := by
  obtain ⟨j,hj⟩ := hm
  have H : (m:ℝ)-(q:ℝ)-(l:ℝ)=(D:ℝ)*(j:ℝ) := by exact_mod_cast hj
  by_cases hz : j=0
  · rw [hz,Int.cast_zero,mul_zero] at H
    have he : (q:ℝ)=(m:ℝ)-(l:ℝ) := by linarith
    have Hb := abs_sub (m:ℝ) (l:ℝ)
    rw [← he,abs_of_nonneg (Nat.cast_nonneg q)] at Hb; linarith
  · have hj1 : (1:ℝ)≤|(j:ℝ)| := by exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hz) : 1≤|j|)
    have Hd := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) D) hj1
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),← abs_mul,← H] at Hd
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] at Hd
    have hd : 4*(q:ℝ)≤D := by exact_mod_cast hD
    linarith [abs_sub ((m:ℝ)-(q:ℝ)) (l:ℝ),abs_sub (m:ℝ) (q:ℝ),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]

theorem groupedWindow_coefficient_le (D Q : ℕ) [NeZero Q] (z : ZMod Q) (m : ℤ) :
    ‖fourierCoeff (complexWindow (groupedWindow D Q z)) m‖≤1 := by
  let B := groupedWindow D Q z
  have hB (z' : ZMod Q) (t : UnitAddCircle) : 0≤groupedWindow D Q z' t := by
    obtain ⟨y,rfl⟩ := Quotient.exists_rep t
    rw [groupedWindow_apply]; exact gridPartition_nonneg ..
  have hb (t : UnitAddCircle) : B t≤1 := (single_le_sum (s := (univ : Finset (ZMod Q))) (f := fun z' ↦ groupedWindow D Q z' t)
    (fun z' _ ↦ hB z' t) (mem_univ z)).trans_eq (groupedWindow_sum D Q t)
  unfold fourierCoeff
  have H := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (f := fun t : UnitAddCircle ↦ fourier (-m) t • (complexWindow B t)) (C := 1)
    (Filter.Eventually.of_forall fun t ↦ by
      rw [norm_smul,show ‖fourier (-m) t‖=1 by simp [fourier_apply],one_mul]
      change ‖(B t:ℂ)‖≤1; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤B t from hB z t)]; exact hb t)
  simpa only [probReal_univ,mul_one] using H

/-- The offset support of the entire masked main window starts at
`49q/50`, uniformly in the tilt and in all heavy nodes. -/
theorem grouped_main_mode_zero {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (H : Finset (GridCell h K (D*Q))) (q R : ℕ) (hq : 0<q) (hD : 4*q≤D) (z : ZMod Q)
    (ζ : Space h) (v : Fin (h+1) → ℤ) (hm : 50*|(v (Fin.last h):ℝ)|<49*(q:ℝ)) :
    mFourierCoeff (maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q z)) (maskWindow H q R z) q ζ) v=0 := by
  obtain ⟨S,a,he,_,ha⟩ := maskWindow_spectrum H q R hq hD z
  have hf (θ : UnitAddTorus (Fin h)) : complexWindow (angularCutoff h) θ=cutoffSchwartz h (fromTorus 1 θ) := by
    change ((angularCutoff h θ:ℝ):ℂ)=_; rw [angularCutoff_chart]; rfl
  rw [he,maskedPacket_expansion _ (cutoffSchwartz h) hf (fun θ hh ↦ by change ((angularCutoff h θ:ℝ):ℂ)=0; simp [hh])]
  apply sum_eq_zero; intro w hw
  rw [cellPacket_coefficient _ (cutoffSchwartz_support h)]
  have hd : ¬(D:ℤ)∣v (Fin.last h)-q-w (Fin.last h) := fun hd ↦
    (not_le.mpr hm) (grouped_offset_separation hD (split_mode_bound (ha w hw).1).2 hd)
  have hz := groupedWindow_fourier_zero D Q z hd
  change _*(fourierCoeff (fun t ↦ (groupedWindow D Q z t:ℂ)) _*_) = 0
  rw [hz,zero_mul,mul_zero]

/-- Weighted off-cone leakage for a full grouped main window, with
arbitrary power gain in the carrier frequency. -/
theorem grouped_main_leakage (h t u : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q],
    ∀ (H : Finset (GridCell h K (D*Q))) (L q R : ℕ), 0<q → 4*q≤D → 8*(4+2*L)≤q →
    ∀ (z : ZMod Q) (ζ : Space h), (∑ i, |ζ i|)≤1/32 → ∀ T : Finset (Fin (h+1) → ℤ), (∀ v ∈ T, ¬inTestCone L v) →
    (∑ v ∈ T, (1+modeMass v)^t*‖mFourierCoeff (maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q z))
      (maskWindow H q R z) q ζ) v‖) ≤ ((2*q+1:ℕ):ℝ)^(h+1)*C/(q:ℝ)^u := by
  let d := h+1
  let E := (((3:ℝ)^d)^2*4^d)
  let c := 8*(d:ℝ)
  obtain ⟨A,hA,HA⟩ := cutoffSchwartz_decay h (t+2*d+u)
  refine ⟨(c^(t+2*d)*(2*c)^u*A)*E,by dsimp [c,E]; positivity,?_⟩
  intro K D Q _ _ _ H L q R hq hD hL z ζ hζ T hT
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hf (θ : UnitAddTorus (Fin h)) : complexWindow (angularCutoff h) θ=cutoffSchwartz h (fromTorus 1 θ) := by
    change ((angularCutoff h θ:ℝ):ℂ)=_; rw [angularCutoff_chart]; rfl
  apply (projected_packet_sum H q R t hq hD z _ _ hf
    (fun θ hh ↦ by change ((angularCutoff h θ:ℝ):ℂ)=0; simp [hh]) _ ζ T
    (E := (c^(t+2*d)*(c/((q:ℝ)/2))^u*A)*E) (by dsimp [c,E]; positivity) ?_).trans_eq
  · rw [show c/((q:ℝ)/2)=(2*c)/(q:ℝ) by field_simp,div_pow]; ring
  intro w hw
  have H' := high_packet_leakage t u L (cutoffSchwartz h) (cutoffSchwartz_support h)
    (complexWindow (groupedWindow D Q z)) (fun i ↦ w i.castSucc) (q:ℤ) (w (Fin.last h)) ζ hζ
    (by simpa only [Int.cast_natCast,abs_of_pos hq'] using (split_mode_bound hw).1)
    (K := 1) (H := (q:ℝ)/2) le_rfl (by positivity) hA zero_le_one
    (by simpa only [div_one] using HA) T hT (fun v _ ↦ ⟨groupedWindow_coefficient_le ..,?_⟩)
  · simpa only [mul_one,one_mul,d,c,E] using H'
  intro hv
  have hd : (D:ℤ) ∣ v (Fin.last h)-q-w (Fin.last h) := by
    by_contra hz; exact hv (groupedWindow_fourier_zero D Q z hz)
  have hr := grouped_offset_separation hD (split_mode_bound hw).2 hd
  have hL' : 8*(4+2*(L:ℝ))≤q := by exact_mod_cast hL
  simp only [Int.cast_natCast,abs_of_pos hq']
  exact ⟨by linarith,by linarith,by linarith⟩

end ShallowSobolev
