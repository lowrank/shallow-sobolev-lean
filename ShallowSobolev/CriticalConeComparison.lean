module

public import ShallowSobolev.AveragedComparison
public import ShallowSobolev.BandPairing

/-! # Spatial comparison with a uniform off-cone error

The signed test has the same Fourier magnitudes as the original one.
For a network of ball norm at most two, the cost of the discarded modes
is bounded by a fixed constant times n^M times their weighted sum.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real InnerProductSpace

namespace ShallowSobolev

theorem critical_cone_comparison (h k : ℕ) (hh : 1≤h) (hk : 1≤k) (c : ℝ) :
    let L := criticalWindow (h+1) k
    let M := 2*(k+1)+h
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ (I : Finset ℕ) (q : ℕ → ℕ), I.Nonempty → (∀ i∈I, 1≤q i) →
      (∀ i∈I, ∀ j∈I, i<j → 2*q i≤q j) →
      ∀ (F : Target (h+1)), (∀ z, ⟪F,z⟫_ℝ=criticalResponse k I q c z) →
      ∀ {n : ℕ} (_hn : 1≤n) (G : Network (h+1) n), ‖G.toLp k‖≤2 → ∀ (X : C(UnitAddTorus (Fin (h+1)),ℂ)) (A Y : ℝ),
      (∀ T, (∑ v∈T, (1+|(v (Fin.last h):ℝ)|)^M*‖mFourierCoeff X v‖^2)≤A) →
      (∀ T, (∀ v∈T, ¬inTestCone L v) → weightedSpectrum T M X≤Y) →
      |radialMap k I q c (signedReal k X)-networkMap k L G (signedReal k X)|≤
        ‖F-G.toLp k‖*Real.sqrt (C*A)+D*(n:ℝ)^M*Y := by
  classical
  intro L M
  obtain ⟨C,D,hC,hD,H⟩ := full_cone_error_split h k hh hk
  let α := 2 * |c| * (criticalParameterMeasure h).real univ
  let U₀ : ℝ := 2*(2:ℝ)^(h+2)+3
  let V₀ : ℝ := 4+2*L
  let P := (U₀*V₀)^M
  let D' := 1+α+Real.sqrt D*2*P
  have ha : 0≤α := by dsimp only [α]; positivity
  have hP : 0≤P := by dsimp [P,U₀,V₀]; positivity
  have hd' : 0<D' := by dsimp only [D']; positivity
  refine ⟨C,D',hC,hd',?_⟩
  intro I q hI hq hsep F hF n hn G hG X A Y hA hY
  let U := ((-1:ℝ)^(k+1)) • X
  have he : realPart U=signedReal k X := by simp only [U,signedReal,map_smul,_root_.smul_apply]
  have hnrm (v) : ‖mFourierCoeff U v‖=‖mFourierCoeff X v‖ := by
    change ‖coefficientMap v (((-1:ℝ)^(k+1)) • X)‖=_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]; rfl
  have hU := cone_summable_of_estimates (L := L) (M := M) (by dsimp [M]; omega) (mFourierCoeff U)
    (fun T _ ↦ by simpa only [hnrm] using (show (∑ v∈T, (1+|(v (Fin.last h):ℝ)|)^M*‖mFourierCoeff X v‖^2)≤A from hA T))
    (fun T hT ↦ by simp only [hnrm]; exact (weightedSpectrum_dominates T M X).trans (hY T hT))
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hcost (v : Fin (h+1) → ℤ) :
      α+Real.sqrt (D*‖G.toLp k‖^2*(((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)^M)≤D'*(n:ℝ)^M*(1+modeMass v)^M := by
    let s := (((2*(2^(h+2)*n)+3)*coneStride L v:ℕ):ℝ)
    let w := 1+modeMass v
    have hw : 1≤w := le_add_of_nonneg_right (modeMass_nonneg v)
    have hstride : 1≤(coneStride L v:ℝ) := by rw [coneStride_mass]; linarith [modeMass_nonneg v,Nat.cast_nonneg (α := ℝ) L]
    have hs : 1≤s := by dsimp only [s]; rw [Nat.cast_mul]; apply one_le_mul_of_one_le_of_one_le _ hstride; exact_mod_cast (by omega : 1≤2*(2^(h+2)*n)+3)
    have hsb : s≤(U₀*V₀)*((n:ℝ)*w) := by
      have hu : ((2*(2^(h+2)*n)+3:ℕ):ℝ)≤U₀*n := by dsimp only [U₀]; push_cast; linarith
      have hv : (coneStride L v:ℝ)≤V₀*w := by rw [coneStride_mass]; dsimp only [V₀,w]; nlinarith [modeMass_nonneg v,mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (modeMass_nonneg v)]
      dsimp only [s]; rw [Nat.cast_mul]
      exact (mul_le_mul hu hv (Nat.cast_nonneg _) (by dsimp [U₀]; positivity)).trans_eq (by ring)
    have hsM : s^M≤P*((n:ℝ)^M*w^M) := by simpa only [mul_pow,P] using pow_le_pow_left₀ (zero_le_one.trans hs) hsb M
    have hs1 := one_le_pow₀ hs (n := M)
    have hr := Real.sqrt_le_self_iff.mpr (Or.inr hs1)
    have hmul : 1≤(n:ℝ)^M*w^M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') (one_le_pow₀ hw)
    change α+Real.sqrt (D*‖G.toLp k‖^2*s^M)≤D'*(n:ℝ)^M*w^M
    rw [Real.sqrt_mul (mul_nonneg hD.le (sq_nonneg _)),Real.sqrt_mul hD.le,Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ α*((n:ℝ)^M*w^M)+(Real.sqrt D*2)*(P*((n:ℝ)^M*w^M)) := add_le_add (le_mul_of_one_le_right ha hmul)
        (mul_le_mul (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg D)) (hr.trans hsM) (Real.sqrt_nonneg _) (by positivity))
      _ ≤ _ := by dsimp only [D']; nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg n) M) (pow_nonneg (zero_le_one.trans hw) M)]
  rw [← he,radialMap_apply]
  apply H I q c hI hq hsep F hF G U hU A (D'*(n:ℝ)^M*Y)
  intro T
  refine ⟨?_,?_⟩
  · have hz (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
    simp only [hz,hnrm]; exact hA _
  · let S := T \ T.filter (inTestCone L)
    have hS (v) (hv : v∈S) : ¬inTestCone L v := fun he ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,he⟩)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hY S hS) (mul_nonneg hd'.le (pow_nonneg (Nat.cast_nonneg n) _)))
    dsimp only [weightedSpectrum]; rw [mul_sum]
    apply sum_le_sum; intro v _
    rw [hnrm]
    exact (mul_le_mul_of_nonneg_right (hcost v) (norm_nonneg _)).trans_eq (by ring)

end ShallowSobolev
