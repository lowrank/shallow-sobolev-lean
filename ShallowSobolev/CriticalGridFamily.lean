module

public import ShallowSobolev.FamilyPairing
public import ShallowSobolev.ScaledBudget

/-! # A frozen test for every reference slope and every network

The constants are chosen in order. The grid and moment orders fix the
loss from a single heavy cell. The frequency ratio and the occupancy
threshold are then chosen to retain half of the uncorrected diagonal.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

private theorem weightedSpectrum_real_smul {d : ℕ} (S : Finset (Fin d → ℤ)) (t : ℕ) (a : ℝ) (ha : 0≤a)
    (U : C(UnitAddTorus (Fin d),ℂ)) : weightedSpectrum S t (a • U)=a*weightedSpectrum S t U := by
  unfold weightedSpectrum; rw [mul_sum]
  apply sum_congr rfl; intro v _
  change _*‖coefficientMap v (a • U)‖=a*(_*‖coefficientMap v U‖)
  rw [map_smul,norm_smul,Real.norm_of_nonneg ha]; ring

private theorem response_budget {D E rank B lam r U J n g loss c : ℝ} (hD : 0<D) (hJ : 0<J) (hn : 0<n)
    (hlam : 0<lam) (hr : 0<r) (hrank : 0≤rank) (hc : 0≤c)
    (hB : B=lam*(n/J)) (hcount : loss≤2*g*n/B) (hl : 12*rank*g/D≤lam)
    (hu : 12*U/D≤r) {leak : ℝ} (he : E*leak≤D/6) :
    (c*D/2)*Real.sqrt J ≤ (c*(Real.sqrt J)⁻¹)*(J*D-rank*loss-J*(E*leak)-J*(2*U/r)) := by
  have hR : rank*loss≤J*(D/6) := by
    apply (mul_le_mul_of_nonneg_left hcount hrank).trans
    rw [hB]
    have heq : rank*(2*g*n/(lam*(n/J)))=J*(2*rank*g/lam) := by field_simp
    rw [heq]; apply mul_le_mul_of_nonneg_left _ hJ.le
    rw [div_le_div_iff₀ hlam (by norm_num)]; linarith [(div_le_iff₀ hD).mp hl]
  have hU : 2*U/r≤D/6 := by rw [div_le_div_iff₀ hr (by norm_num)]; linarith [(div_le_iff₀ hD).mp hu]
  have hd : J*(D/2)≤J*D-rank*loss-J*(E*leak)-J*(2*U/r) := by
    linarith [mul_le_mul_of_nonneg_left he hJ.le,mul_le_mul_of_nonneg_left hU hJ.le]
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (mul_nonneg hc (inv_nonneg.mpr (Real.sqrt_nonneg J))))
  field_simp [(Real.sqrt_pos.mpr hJ).ne']; rw [Real.sq_sqrt hJ.le]

set_option maxHeartbeats 1500000 in
theorem frozen_window_tests (h k : ℕ) (hh : 1≤h) (hk : 1≤k) {c : ℝ} (hc : 0<c) :
    let p := k+1
    let t := 2*p+h
    let L := criticalWindow (h+1) k
    ∃ (r : ℕ) (a E W₀ : ℝ), 3≤r ∧ 0<a ∧ 0<E ∧ ∀ {W J n : ℕ}, 4≤W → W₀≤W →
      W^windowExponent h p≤n → n≤W^(2*windowExponent h p) → 0<J → J≤W^3 →
      ∀ (q : ℕ → ℕ), (∀ j, W≤q j ∧ q j≤W^3) → (∀ j∈range J, q j%2=p%2) →
      (∀ i∈range J, ∀ j∈range J, i<j → r*q i≤q j) → (∀ j, OffsetGrouping (W^11) (q j)) →
      ∀ (G : Network (h+1) n) (ξ : Space h), ∃ U : Space h → C(UnitAddTorus (Fin (h+1)),ℂ),
        Continuous U ∧ networkMap k L G (signedReal k (U ξ))=0 ∧
        ∀ ζ : Space h, ‖ζ‖≤1 → (∑ j, |ζ j|)≤1/32 →
          a*Real.sqrt J≤radialMap k (range J) q c (signedReal k (U ζ)) ∧
          (∀ T, (∀ v∈T, ¬inTestCone L v) → weightedSpectrum T t (U ζ)≤3/(n:ℝ)^(t+1)) ∧
          ∀ M T, ((W:ℝ)^5)^h*sampledSpectrum p (h+1) ((W:ℝ)^5) ζ M T (U ζ)≤E*((J:ℝ)*((n:ℝ)/J)^(2*p)) := by
  classical
  intro p t L
  have hp₂ : 2≤p := by dsimp [p]; omega
  let l := h+1
  let R := gridOrder h p l t
  let e := windowExponent h p
  let b := leakageDegree h p t
  let g := weightDegree h p
  let D := diagonalMass h L
  let E := carrierSize h
  let rank := E*(8*R*(boxDenominator (h+1) R:ℝ)^(h+1))
  let inc : ℕ := 2^(h+1)*2^(h+2)
  have hD : 0<D := diagonalMass_pos ..
  have hE : 0<E := carrierSize_pos h
  have hrank : 0≤rank := by dsimp only [rank]; positivity
  obtain ⟨A,B₀,hA,hB₀,HG⟩ := fixed_slope_grid_test R
  obtain ⟨C,hC,HE⟩ := frozen_family_energy h R p l hp₂ A hA
  obtain ⟨CL,hCL,HL⟩ := scaled_band_leakage h p l t
  let top := E*(1+2*A 0)
  let lam := max 1 (12*rank*inc/D)
  have hlam : 1≤lam := le_max_left ..
  obtain ⟨r,hr⟩ := exists_nat_ge (max 3 (12*top/D))
  have hr₃ : 3≤r := by exact_mod_cast (le_max_left ..).trans hr
  let W₀ := max (max (max (4*Real.pi*(h+1:ℕ)^2) (8*Real.pi)) (max B₀ CL))
    (max (max ((8*(4+2*L):ℕ):ℝ) ((2^(h+2):ℕ):ℝ)) (6*E/D))
  let cost := 8+8*lam^(2*p-1)*(inc:ℝ)
  refine ⟨r,c*D/2,1+C*cost,W₀,hr₃,by positivity,by dsimp [cost]; positivity,?_⟩
  intro W J n hW hw₀ hn₀ hn₁ hJ₀ hJ q hq hpar hsep G net ξ
  let w : ℝ := W
  have hw : 1≤w := by dsimp only [w]; exact_mod_cast (by omega : 1≤W)
  have hw₄ : 4≤w := by dsimp only [w]; exact_mod_cast hW
  have hwp := zero_lt_one.trans_le hw
  have hwN : 2^(h+2)≤W := by exact_mod_cast (show ((2^(h+2):ℕ):ℝ)≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hwL : 8*(4+2*L)≤W := by exact_mod_cast (show ((8*(4+2*L):ℕ):ℝ)≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hπ : 4*Real.pi*(h+1:ℕ)^2≤w := (show _≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hπ' : 8*Real.pi≤w := (show _≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hCL' : CL≤w := (show _≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hB₁ : B₀≤w := (show _≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  have hsmall : 6*E/D≤w := (show _≤W₀ by dsimp only [W₀]; simp [le_max_iff]).trans hw₀
  let K := W^5
  let V := W^11
  let N := 2^(h+2)*n
  have hwNat : 1≤W := by omega
  have hwPow (a d : ℕ) (had : a≤d) := Nat.pow_le_pow_right hwNat had
  have hwK : W≤K := by simpa only [pow_one] using hwPow 1 5 (by decide)
  have hK : 3≤K := by omega
  have hKV : K≤V := hwPow 5 11 (by decide)
  have hV := hK.trans hKV
  let : NeZero K := ⟨by omega⟩
  let : NeZero V := ⟨by omega⟩
  have hn : 1≤n := (one_le_pow₀ hwNat).trans hn₀
  have hN : 1≤N := Nat.mul_pos (by positivity) hn
  let I := range J
  let x (j : ℕ) := (q j:ℝ)^h
  let γ (j : ℕ) := (q j:ℝ)^((h:ℝ)*((p:ℝ)-1/2))
  let S := ∑ j∈I, γ j
  obtain ⟨hγx,hsep',hS⟩ := window_weights hh hp₂ hwNat hJ hr₃ q hq hsep
  have hγ (j) : 0≤γ j := zero_le_one.trans (hγx j).2.1
  have hgeq : (fun j ↦ (x j)^((p:ℝ)-1/2))=γ := funext fun j ↦ (hγx j).2.2
  have hs : 0≤S := sum_nonneg fun j _ ↦ hγ j
  let θ := fun j ↦ (fromTorus 1 (angularPart (networkNodes net j))).ofLp
  let y := fun j ↦ tiltOffset ξ (networkNodes net j)
  obtain ⟨κ,hκ,hzero⟩ := HG (K := K) hV ξ net
  let Wc (C : GridCell h K V) := complexWindow ⟨periodicCell (offsetCenter C.2) (κ C),
    periodicCell_continuous (hκ C).1 (offset_support_third hV (hκ C).2.1)⟩
  have hWc (C) (y : UnitAddCircle) : Wc C y=(periodicCell (offsetCenter C.2) (κ C) y:ℂ) := rfl
  let B := lam*((n:ℝ)/J)
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ₀
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hB : 0<B := mul_pos (zero_lt_one.trans_le hlam) (div_pos hn' hj)
  let occ (C : GridCell h K V) := (cellNodes θ y C).card
  let F (j : ℕ) := heavyCells occ (B/(V*x j))
  let U := frozenFamily I q G F R γ Wc
  refine ⟨U,frozenFamily_continuous ..,?_,?_⟩
  · have hz (j : Fin N) : (signedReal k (U ξ)) (networkNodes net j)=0 := by
      change (-1:ℝ)^(k+1)*((U ξ) (networkNodes net j)).re=0
      apply mul_eq_zero_of_right
      simp only [U,frozenFamily,ContinuousMap.sum_apply,ContinuousMap.smul_apply,Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      apply sum_eq_zero; intro i _
      obtain ⟨P,_,H⟩ := (G i).band_real (F i) R κ Wc hWc ξ
      rw [H,(hzero P (angularCutoff h) (q i)).1 j,mul_zero]
    change networkTorusResponse k L net _=0
    exact (networkTorusResponse_congr k L net (w := (0 : C(UnitAddTorus (Fin (h+1)),ℝ))) (fun j ↦ hz j)).trans (networkMap k L net).map_zero
  · intro ζ hζ hl₁
    have hLeak (j) := HL hW hCL' hπ' (hq j).1 (hq j).2 (G j) (F j) L (hwL.trans (hq j).1) hB₀ hB₁ Wc
      (fun C m ↦ by simpa only [V,Wc,complexWindow,ContinuousMap.coe_mk,R,Nat.cast_pow] using (hκ C).2.2.2.2 m) ζ hl₁
    have hw3 : W≤W^3 := by simpa using hwPow 1 3 (by decide)
    have hqH (j) : ((q j+4*L+2:ℕ):ℝ)≤w^8 := by
      have hh : q j+4*L+2≤W^8 := by
        apply le_trans _ (hwPow 4 8 (by decide))
        rw [pow_succ W 3]
        have ht := Nat.mul_le_mul_left (W^3) (by omega : 2≤W)
        have := (hq j).2; omega
      dsimp only [w]; exact_mod_cast hh
    have hcount := (grid_cell_budget (K := K) (V := V) θ y p hp₂ I x (fun j _ ↦ (hγx j).1)
      (fun i hi j hj hij ↦ (hsep' i hi j hj hij).1) hB).1
    have hqw (j) : (q j:ℝ)≤w^3 := by dsimp only [w]; exact_mod_cast (hq j).2
    have gain (a : ℕ) (ha : g+a≤b) : S*(1/w^b)≤1/w^a := by
      calc
        _ ≤ w^g*(1/w)^b := by rw [one_div_pow]; gcongr
        _ ≤ _ := pow_div_gain hw ha
    have hfirst := frozen_family_response k R t I q G F κ Wc hWc (hA 0) (fun C ↦ (hκ C).2.1)
      (fun C u ↦ by simpa only [iteratedDeriv_zero,pow_zero,mul_one] using (hκ C).2.2.2.1 0 u) ζ
      (by exact_mod_cast (by omega : 2≤r) : (2:ℝ)≤r) hc.le (fun _ ↦ 1/w^b)
      (fun j _ ↦ ⟨by have := (hq j).1; omega,hpar j ‹_›,hqH j,(hγx j).2.1⟩)
      (fun i hi j hj hij ↦ ⟨by have h₁ := (hq i).1; have h₂ := (Nat.mul_le_mul_right (q i) hr₃).trans (hsep i hi j hj hij); omega,(hsep' i hi j hj hij).2⟩)
      (fun j _ ↦ ⟨by positivity,(fun T ht ↦ (hLeak j T).1 ht)⟩)
    have hg1 : E*(S*(1/w^b))≤D/6 := by
      apply (mul_le_mul_of_nonneg_left (gain 1 (by dsimp only [b,g,leakageDegree]; omega)) hE.le).trans
      rw [pow_one,mul_one_div,div_le_div_iff₀ hwp (by norm_num)]
      linarith [(div_le_iff₀ hD).mp hsmall]
    have hcnt : (∑ j∈I, ((F j).card:ℝ)/((V:ℝ)*x j))≤2*(inc:ℝ)*n/B := by
      apply hcount.trans_eq
      dsimp only [inc]; push_cast; ring
    have hbd := response_budget hD hj hn' (zero_lt_one.trans_le hlam) (by exact_mod_cast (by omega : 0<r) : (0:ℝ)<r)
      hrank hc.le (B := B) rfl hcnt (le_max_right ..) ((le_max_right ..).trans hr) hg1
    refine ⟨hbd.trans (le_trans (le_of_eq ?_) hfirst),?_,?_⟩
    · simp only [I,card_range,← sum_mul]; rfl
    · intro T ht
      have hb' : g+2*e*(t+1)≤b := (Nat.add_le_add_left (Nat.mul_le_mul_left (2*e) (by omega : t+1≤t+2)) g).trans (by dsimp only [g,b,e,leakageDegree]; omega)
      have hnM : (n:ℝ)^(t+1)≤w^(2*e*(t+1)) := by
        rw [pow_mul w (2*e)]; apply pow_le_pow_left₀ (Nat.cast_nonneg _); dsimp only [w,e]; exact_mod_cast hn₁
      apply (weightedSpectrum_sum T t I _).trans
      calc
        _ ≤ ∑ j∈I, γ j*(3/w^b) := sum_le_sum fun j _ ↦ (weightedSpectrum_real_smul T t _ (hγ j) _).le.trans
          (mul_le_mul_of_nonneg_left ((hLeak j T).2 ht) (hγ j))
        _ = 3*(S*(1/w^b)) := by rw [← sum_mul]; dsimp only [S]; ring
        _ ≤ 3/(n:ℝ)^(t+1) := by
          rw [div_eq_mul_one_div _ ((n:ℝ)^(t+1))]
          exact mul_le_mul_of_nonneg_left ((gain _ hb').trans (one_div_le_one_div_of_le (pow_pos hn' _) hnM)) (by norm_num)
    · intro M T
      have hδ (j) : 4*Real.pi*(h+1:ℕ)^2*(q j:ℝ)/(K:ℝ)≤1/w := by
        dsimp only [K]; rw [Nat.cast_pow]
        apply (div_le_div_iff₀ (pow_pos hwp 5) hwp).mpr
        calc
          _ ≤ w*w^3*w := by gcongr; exact hqw j
          _ = _ := by dsimp only [w]; ring
      have H := HE hK hKV hN θ y I q G x B (1/w) hB ((div_le_one hwp).mpr hw) (fun j _ ↦ (hγx j).1)
        (fun i hi j hj hij ↦ (hsep' i hi j hj hij).1)
        (fun j _ ↦ ⟨(hq j).2.trans (hwPow 3 5 (by decide)),hδ j⟩) (by positivity) κ Wc
        (fun C ↦ ⟨(hκ C).1,(hκ C).2.1,(hκ C).2.2.2.1⟩) hWc ζ hζ M T
      dsimp only at H
      rw [hgeq] at H
      change (K:ℝ)^h*sampledSpectrum p l K ζ M T (U ζ)≤C*(2*(K:ℝ)^h*((V:ℝ)^p*S+((V:ℝ)*N)^p*(1/w)^(R-(l+p))*S)^2+8*B^(2*p-1)*(2^(h+1)*N:ℕ)) at H
      have hK' : (K:ℝ)=(W:ℝ)^5 := Nat.cast_pow ..
      have hV' : (V:ℝ)=(W:ℝ)^11 := Nat.cast_pow ..
      rw [hK',hV'] at H
      have H' := scale_budget (l := l) (t := t) hp₂ hW hwN hn₀ hn₁ hJ₀ hJ (lam := lam) hs hS
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1) : C*cost≤1+C*cost) (by positivity : 0≤(J:ℝ)*((n:ℝ)/J)^(2*p)))
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left H' hC)
      exact H

end ShallowSobolev
