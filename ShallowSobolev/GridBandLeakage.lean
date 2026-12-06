module

public import ShallowSobolev.CellLeakage

/-! # The two leakage bounds for a full frequency band

Each offset group contributes one masked main window. Each grid cell
contributes one local correction. Summing their weighted Fourier bounds
gives the low-offset and off-cone estimates for the assembled band.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real InnerProductSpace

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def weightedSpectrum {d : ℕ} (T : Finset (Fin d → ℤ)) (t : ℕ) (U : C(UnitAddTorus (Fin d),ℂ)) : ℝ :=
  ∑ v ∈ T, (1+modeMass v)^t*‖mFourierCoeff U v‖

theorem weightedSpectrum_sum {d : ℕ} {ι : Type*} (T : Finset (Fin d → ℤ)) (t : ℕ) (S : Finset ι)
    (f : ι → C(UnitAddTorus (Fin d),ℂ)) : weightedSpectrum T t (∑ i ∈ S, f i) ≤ ∑ i ∈ S, weightedSpectrum T t (f i) := by
  have he (v : Fin d → ℤ) : mFourierCoeff (⇑(∑ i ∈ S, f i)) v=∑ i ∈ S, mFourierCoeff (f i) v := by
    simpa only [one_smul,one_mul] using torus_coefficient_sum S f (fun _ ↦ 1) v
  simp only [weightedSpectrum,he]
  rw [sum_comm (s := S)]
  apply sum_le_sum; intro v _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg (by linarith [modeMass_nonneg v]) _)

theorem weightedSpectrum_sub {d : ℕ} (T : Finset (Fin d → ℤ)) (t : ℕ) (U V : C(UnitAddTorus (Fin d),ℂ)) :
    weightedSpectrum T t (U-V)≤weightedSpectrum T t U+weightedSpectrum T t V := by
  unfold weightedSpectrum
  rw [← sum_add_distrib]
  apply sum_le_sum; intro v _
  have he : mFourierCoeff ⇑(U-V) v=mFourierCoeff U v-mFourierCoeff V v := by
    unfold mFourierCoeff; simp only [ContinuousMap.sub_apply,smul_sub]
    exact integral_sub (((mFourier (-v)).continuous.smul U.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((mFourier (-v)).continuous.smul V.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (pow_nonneg (by linarith [modeMass_nonneg v]) _)

theorem weightedSpectrum_split {d : ℕ} (T : Finset (Fin d → ℤ)) (t : ℕ) (U : C(UnitAddTorus (Fin d),ℂ))
    (P : (Fin d → ℤ) → Prop) [DecidablePred P] :
    weightedSpectrum T t U=weightedSpectrum (T.filter P) t U+weightedSpectrum (T.filter (fun v ↦ ¬P v)) t U := by
  unfold weightedSpectrum; rw [sum_filter_add_sum_filter_not]

def mainGridBand {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (q R : ℕ) (ζ : Space h) : C(UnitAddTorus (Fin (h+1)),ℂ) :=
  ∑ z : ZMod Q, maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q z)) (maskWindow F q R z) q ζ

def correctionGridBand {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (q R : ℕ) (B : GridCell h K (D*Q) → C(UnitAddCircle,ℂ))
    (ζ : Space h) : C(UnitAddTorus (Fin (h+1)),ℂ) :=
  ∑ C : GridCell h K (D*Q), maskedPacket (cellAngular C.1) (B C) (maskWindow F q R (gridClass D Q C.2)) q ζ

theorem mainGridBand_mode_zero {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q]
    (F : Finset (GridCell h K (D*Q))) (q R : ℕ) (hq : 0<q) (hD : 4*q≤D)
    (ζ : Space h) (v : Fin (h+1) → ℤ) (hm : 50*|(v (Fin.last h):ℝ)|<49*(q:ℝ)) :
    mFourierCoeff (mainGridBand F q R ζ) v=0 := by
  let f (z : ZMod Q) := maskedPacket (complexWindow (angularCutoff h)) (complexWindow (groupedWindow D Q z)) (maskWindow F q R z) q ζ
  have H := torus_coefficient_sum univ f (fun _ ↦ 1) v
  simp only [one_smul,one_mul] at H
  exact H.trans (sum_eq_zero (fun z _ ↦ grouped_main_mode_zero F q R hq hD z ζ v hm))

theorem grid_band_leakage (h t u : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q],
    3≤K → ∀ (F : Finset (GridCell h K (D*Q))) (L q R : ℕ), 0<q → 4*q≤D → 8*(4+2*L)≤q →
    ∀ (H b : ℝ), 1≤H → 0≤b → (q:ℝ)≤H → ∀ (B : GridCell h K (D*Q) → C(UnitAddCircle,ℂ)),
    (∀ C m, ‖fourierCoeff (B C) m‖≤b*min 1 ((|-2*Real.pi*m|/((D*Q:ℕ):ℝ))^R)) →
    ∀ (ζ : Space h), (∑ j, |ζ j|)≤1/32 → ∀ (T : Finset (Fin (h+1) → ℤ)),
    let d := h+1
    let size := ((2*q+1:ℕ):ℝ)^d
    let V := ((D*Q:ℕ):ℝ)
    let A := (K:ℝ)^h*V*(size*C*b)
    let Zlo := A*(H+K)^(t+2*d)*(8*Real.pi*H/V)^R
    let Zhi := A*(K:ℝ)^(t+2*d)*((K:ℝ)/H)^u
    let M := mainGridBand F q R ζ
    let Y := correctionGridBand F q R B ζ
    ((∀ v ∈ T, |(v (Fin.last h):ℝ)|≤H) → weightedSpectrum T t Y≤Zlo) ∧
    ((∀ v ∈ T, ¬inTestCone L v) → weightedSpectrum T t (M-Y)≤Q*(size*C/(q:ℝ)^u)+Zlo+Zhi) := by
  classical
  obtain ⟨C₀,hC₀,H₀⟩ := grouped_main_leakage h t u
  obtain ⟨C₁,hC₁,H₁⟩ := corrected_cell_leakage h t u
  let C := C₀+C₁
  refine ⟨C,add_nonneg hC₀ hC₁,?_⟩
  intro K D Q _ _ _ hK F L q R hq hD hL H b hH hb hqH B hB ζ hζ T
  let d := h+1
  let size := ((2*q+1:ℕ):ℝ)^d
  let V : ℝ := (D*Q:ℕ)
  let f (a : GridCell h K (D*Q)) := maskedPacket (cellAngular a.1) (B a) (maskWindow F q R (gridClass D Q a.2)) q ζ
  let Y := correctionGridBand F q R B ζ
  let M := mainGridBand F q R ζ
  let lo := (H+K)^(t+2*d)*(8*Real.pi*H/V)^R
  let hi := (K:ℝ)^(t+2*d)*((K:ℝ)/H)^u
  let base := (K:ℝ)^h*V*(size*C*b)
  have hlh : 4*(4+2*(L:ℝ))≤H := by
    have hh : 8*(4+2*(L:ℝ))≤q := by exact_mod_cast hL
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hC : C₁≤C := le_add_of_nonneg_left hC₀
  have hc : 0≤size := by dsimp [size]; positivity
  have hcell (a : GridCell h K (D*Q)) (T' : Finset (Fin (h+1) → ℤ)) :=
    H₁ hK F L q R hq hD H b hH hb hqH hlh (gridClass D Q a.2) a.1 (B a) (hB a) ζ hζ T'
  have hsum (T' : Finset (Fin (h+1) → ℤ)) {Z : ℝ} (hZ : 0≤Z) (HH : ∀ a, weightedSpectrum T' t (f a)≤size*C₁*b*Z) :
      weightedSpectrum T' t Y≤base*Z := by
    apply (weightedSpectrum_sum T' t univ f).trans ((sum_le_sum (fun a _ ↦ HH a)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,ZMod.card,nsmul_eq_mul]
    dsimp only [base,V]; push_cast
    change _≤(K:ℝ)^h*((D:ℝ)*Q)*(size*C*b)*Z
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hc) hb) (by positivity : 0≤(K:ℝ)^h*((D:ℝ)*Q))) hZ)
    ring_nf; exact le_rfl
  have hlo (T' : Finset (Fin (h+1) → ℤ)) (HH : ∀ v ∈ T', |(v (Fin.last h):ℝ)|≤H) : weightedSpectrum T' t Y≤base*lo := by
    apply hsum T' (by dsimp [lo,V]; positivity); intro a; apply ((hcell a T').1 HH).trans_eq; ring
  have hhi (T' : Finset (Fin (h+1) → ℤ)) (HH : ∀ v ∈ T', ¬inTestCone L v ∧ H≤|(v (Fin.last h):ℝ)|) :
      weightedSpectrum T' t Y≤base*hi := by
    apply hsum T' (by dsimp [hi]; positivity); intro a; apply ((hcell a T').2 HH).trans_eq; ring
  dsimp only
  constructor
  · intro HH; exact (hlo T HH).trans_eq (by dsimp only [lo,base,size,V,d,C]; ring)
  · intro HT
    have hm : weightedSpectrum T t M≤(Q:ℝ)*(size*C/(q:ℝ)^u) := by
      apply (weightedSpectrum_sum T t univ _).trans
      apply (sum_le_sum (fun z _ ↦ H₀ F L q R hq hD hL z ζ hζ T HT)).trans
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      gcongr; dsimp [C]; linarith
    let P := fun v : Fin (h+1) → ℤ ↦ |(v (Fin.last h):ℝ)|≤H
    have hy : weightedSpectrum T t Y≤base*lo+base*hi := by
      rw [weightedSpectrum_split T t Y P]
      exact add_le_add (hlo _ (fun _ hv ↦ (mem_filter.mp hv).2))
        (hhi _ (fun v hv ↦ ⟨HT v (mem_filter.mp hv).1,le_of_not_ge (mem_filter.mp hv).2⟩))
    apply (weightedSpectrum_sub T t M Y).trans ((add_le_add hm hy).trans_eq ?_)
    dsimp only [lo,hi,base,size,V,d,C]; ring

end ShallowSobolev
