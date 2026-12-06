module

public import ShallowSobolev.OffsetGrouping
public import ShallowSobolev.CarrierSpectrum

/-! # Carrier responses of a corrected frequency band

The diagonal loses the integrated rank deficit. A lower-frequency carrier
annihilates the main band, and tests the correction only on low offset modes.
For higher-frequency carriers the uniform bound of the grid test suffices.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

def signedReal {d : ℕ} (k : ℕ) : C(UnitAddTorus (Fin d),ℂ) →L[ℝ] C(UnitAddTorus (Fin d),ℝ) :=
  ((-1:ℝ)^(k+1)) • realPart

def carrierSize (h : ℕ) := (2*(h+1:ℕ):ℝ)*(2*Real.pi)^(h+1)

theorem carrierSize_pos (h : ℕ) : 0<carrierSize h := by dsimp [carrierSize]; positivity

def diagonalMass (h L : ℕ) := chartMass h*(windowMass (2*L)/2)

theorem diagonalMass_pos (h L : ℕ) : 0<diagonalMass h L :=
  mul_pos (chartMass_pos _) (div_pos (windowMass_pos _) (by norm_num))

def realCarrier (h k q : ℕ) : C(UnitAddTorus (Fin (h+1)),ℝ) :=
  ⟨chartCarrier h k q, continuous_const.mul (((angularCutoff h).continuous.comp
    (continuous_pi fun i ↦ continuous_apply i.castSucc)).mul
      (Complex.continuous_re.comp ((fourier (q:ℤ)).continuous.comp (continuous_apply _))))⟩

theorem diagonal_carrier (h k q : ℕ) (hp : q%2=(k+1)%2) (hq : 2*criticalWindow (h+1) k+1<q) :
    carrierMap h k (criticalWindow (h+1) k) q (realCarrier h k q)=diagonalMass h (criticalWindow (h+1) k) := by
  let I : Finset ℕ := {0}
  let Q (_ : ℕ) := q
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  have ha := target_carrier_sum (k := k) I Q 1 (realCarrier h k q)
  have hb := chartCarrier_response h k I Q 1 (j := 0) (by simp [I]) hp hq (fun i hi hn ↦ False.elim (hn (by simpa [I] using hi)))
  have hc : 0<(q:ℝ)^β := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<q)) _
  change targetTorusResponse k L I Q 1 (realCarrier h k q)=_ at ha
  change targetTorusResponse k L I Q 1 (realCarrier h k q)=_ at hb
  have H := ha.symm.trans hb
  simp only [I,Q,Finset.card_singleton,Nat.cast_one,Real.sqrt_one,inv_one,one_mul,sum_singleton,mul_one] at H
  apply (mul_left_cancel₀ (inv_pos.mpr hc).ne')
  exact H.trans (by dsimp only [diagonalMass,L,β]; ring)

theorem weightedSpectrum_dominates {d : ℕ} (S : Finset (Fin d → ℤ)) (t : ℕ) (U : C(UnitAddTorus (Fin d),ℂ)) :
    (∑ v∈S, ‖mFourierCoeff U v‖)≤weightedSpectrum S t U :=
  sum_le_sum fun v _ ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (modeMass_nonneg v)))

theorem signed_carrier_abs {h : ℕ} (k L r : ℕ) (U : C(UnitAddTorus (Fin (h+1)),ℂ)) :
    |carrierMap h k L r (signedReal k U)|=|carrierFunctional k L r (fun x ↦ (U x).re)| := by
  simp only [signedReal,_root_.smul_apply,map_smul,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; rfl

theorem low_carrier_response {h : ℕ} (k L r t : ℕ) (U : C(UnitAddTorus (Fin (h+1)),ℂ)) {H Y : ℝ}
    (hr : (r+4*L+2:ℕ)≤H)
    (hb : ∀ T, (∀ v∈T, |(v (Fin.last h):ℝ)|≤H) → weightedSpectrum T t U≤Y) :
    |carrierMap h k L r (signedReal k U)|≤carrierSize h*Y := by
  rw [signed_carrier_abs]
  apply carrier_spectral_bound_continuous
  intro T ht
  apply (weightedSpectrum_dominates ..).trans (hb T ?_)
  intro v hv
  have hx := (ht v hv).1
  have he : |(v (Fin.last h):ℝ)|=((v (Fin.last h)).natAbs:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
  exact he.le.trans ((Nat.cast_le.mpr hx).trans hr)

theorem OffsetGrouping.main_before {h K V q : ℕ} [NeZero K] (G : OffsetGrouping V q)
    (F : Finset (GridCell h K V)) (k L r R : ℕ) (hq : 0<q) (hr : 50*(r+4*L+2)<49*q) (ζ : Space h) :
    carrierMap h k L r (signedReal k (G.main F R ζ))=0 := by
  rcases G with ⟨D,Q,rfl,hD,_,hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  apply abs_nonpos_iff.mp
  rw [signed_carrier_abs]
  have H := carrier_spectral_bound_continuous k L r (mainGridBand F q R ζ) (B := 0) (fun T ht ↦ (sum_eq_zero (fun v hv ↦ by
    rw [mainGridBand_mode_zero F q R hq hD ζ v (by
      have hlt : 50*(v (Fin.last h)).natAbs<49*q := by have := (ht v hv).1; omega
      have he : |(v (Fin.last h):ℝ)|=((v (Fin.last h)).natAbs:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
      rw [he]; exact_mod_cast hlt),norm_zero])).le)
  change |carrierFunctional k L r (fun x ↦ (mainGridBand F q R ζ x).re)|≤0
  simpa only [mul_zero] using H

private theorem signedMain_apply {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (F : Finset (GridCell h K (D*Q)))
    (k q R : ℕ) (ζ : Space h) (x : UnitAddTorus (Fin (h+1))) :
    (signedReal k (mainGridBand F q R ζ)) x=chartCarrier h k q x*(1-heavyDeficit F q R (tiltedPoint ζ x)) := by
  let a := angularCutoff h (angularPart x)
  let f := fourier (q:ℤ) (x (Fin.last h))
  let z := chartShear ζ x
  let W (j : ZMod Q) := groupedWindow D Q j (z (Fin.last h))
  let P (j : ZMod Q) := gridMask (q/boxDenominator (h+1) R) R F j z
  let M := ∑ j, W j*P j
  have he : mainGridBand F q R ζ x=(a:ℂ)*f*(M:ℂ) := by
    rw [mainGridBand,ContinuousMap.sum_apply]
    simp only [M,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl; intro j _
    change (a:ℂ)*f*(P j:ℂ)*(W j:ℂ)=_
    rw [Complex.ofReal_mul]; ring
  change (-1:ℝ)^(k+1)*(mainGridBand F q R ζ x).re=_
  rw [he]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  change (-1:ℝ)^(k+1)*(a*f.re*M)=((-1:ℝ)^(k+1)*(a*f.re))*(1-_)
  by_cases ha : a=0
  · simp [ha]
  · have hz : z=tiltedPoint ζ x := chartShear_agrees ζ x ha
    rw [← hz]
    have hdef : heavyDeficit F q R z=1-M := by
      unfold heavyDeficit
      simp only [mul_sub,mul_one,sum_sub_distrib,groupedWindow_sum]; rfl
    rw [hdef]; ring

theorem OffsetGrouping.masked_diagonal {h K V q : ℕ} [NeZero K] (G : OffsetGrouping V q)
    (F : Finset (GridCell h K V)) (k R : ℕ) (hp : q%2=(k+1)%2) (hq : 2*criticalWindow (h+1) k+1<q) (ζ : Space h) :
    let L := criticalWindow (h+1) k
    |carrierMap h k L q (signedReal k (G.main F R ζ))-diagonalMass h L|≤
      carrierSize h*((8*R*(boxDenominator (h+1) R:ℝ)^(h+1))*F.card/((V:ℝ)*(q:ℝ)^h)) := by
  rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  let L := criticalWindow (h+1) k
  dsimp only
  rw [← diagonal_carrier h k q hp hq,abs_sub_comm,← map_sub]
  have he : ⇑(realCarrier h k q-signedReal k (mainGridBand F q R ζ))=
      fun x ↦ chartCarrier h k q x*heavyDeficit F q R (tiltedPoint ζ x) := by
    funext x; rw [ContinuousMap.sub_apply,signedMain_apply]; change chartCarrier h k q x-_=_; ring
  change |carrierFunctional k L q ⇑(realCarrier h k q-signedReal k (mainGridBand F q R ζ))|≤_
  rw [he]
  exact heavy_target_loss hQ k L q q R (by omega) hD hD' F ζ

theorem OffsetGrouping.band_real {h K V q : ℕ} [NeZero K] [NeZero V] (G : OffsetGrouping V q)
    (F : Finset (GridCell h K V)) (R : ℕ) (κ : GridCell h K V → ℝ → ℝ) (W : GridCell h K V → C(UnitAddCircle,ℂ))
    (hW : ∀ C y, W C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) (ζ : Space h) :
    ∃ P : GridCell h K V → UnitAddTorus (Fin (h+1)) → ℝ, (∀ C x, |P C x|≤1) ∧
      ∀ x, ((G.main F R ζ-G.correction F R W ζ) x).re=gridTest κ P (angularCutoff h) q ζ x := by
  rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQ⟩
  let : NeZero D := ⟨hD₀.ne'⟩
  let : NeZero Q := ⟨by omega⟩
  exact ⟨_,fun C x ↦ (abs_of_nonneg (gridMask_bounds ..).1).le.trans (gridMask_bounds ..).2,grid_band_test_eq F q R κ W hW ζ⟩

theorem OffsetGrouping.band_response_bound {h K V q : ℕ} [NeZero K] [NeZero V] (G : OffsetGrouping V q)
    (F : Finset (GridCell h K V)) (k L r R : ℕ) (κ : GridCell h K V → ℝ → ℝ) (W : GridCell h K V → C(UnitAddCircle,ℂ))
    (hW : ∀ C y, W C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ)) {A : ℝ} (hA : 0≤A)
    (hs : ∀ C, tsupport (κ C) ⊆ (fun u ↦ (V:ℝ)*(u-offsetCenter C.2)) ⁻¹' Ioo (-1:ℝ) 1)
    (hb : ∀ C u, |κ C u|≤A) (ζ : Space h) :
    |carrierMap h k L r (signedReal k (G.main F R ζ-G.correction F R W ζ))|≤carrierSize h*(1+2*A) := by
  rw [signed_carrier_abs]
  obtain ⟨P,hP,hg⟩ := G.band_real F R κ W hW ζ
  let U := G.main F R ζ-G.correction F R W ζ
  apply (carrierFunctional_abs_le k L r (fun x ↦ (U x).re) (Complex.continuous_re.comp U.continuous)).trans
  apply mul_le_mul_of_nonneg_left _ (carrierSize_pos h).le
  let : IsProbabilityMeasure (torusMeasure (h+1)) := by dsimp [torusMeasure]; infer_instance
  apply (integral_mono (((Complex.continuous_re.comp U.continuous).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const (1+2*A)) ?_).trans_eq (by simp)
  intro x
  change |((G.main F R ζ-G.correction F R W ζ) x).re|≤1+2*A
  rw [hg,gridTest,abs_mul,abs_mul]
  have hc : |(fourier (q:ℤ) (x (Fin.last h))).re|≤1 := (Complex.abs_re_le_norm _).trans (by simp [fourier_apply])
  have ha := angularCutoff_bounds h (angularPart x)
  rw [abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hc)).trans (gridDifference_bound κ hA hs hb P hP ζ x)

end ShallowSobolev
