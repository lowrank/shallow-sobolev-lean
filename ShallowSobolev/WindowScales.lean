module

public import ShallowSobolev.OffsetGrouping
public import ShallowSobolev.Endpoint

/-! # Dyadic scales for the common grid

A dyadic integer W comparable to the lower end of the frequency window
lets us use integer powers throughout the error estimates. All offset
groupings divide the same grid of W¹¹ intervals.
-/

@[expose] public noncomputable section

open Finset Filter Set
open scoped Real

namespace ShallowSobolev

def windowExponent (h p : ℕ) := 1000*(h+1+p+1)^2

theorem windowExponent_pos (h p : ℕ) : 0<windowExponent h p := by dsimp [windowExponent]; positivity

theorem dyadic_window {h p : ℕ} (W₀ : ℝ) :
    let e := windowExponent h p
    let ε := 1/(1000*(((h+1:ℕ):ℝ)+p+1)^2)
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, let W : ℕ := 2^m
      4≤W ∧ W₀≤(W:ℝ) ∧ W^e≤n ∧ n≤W^(2*e) ∧
      ∀ {r J : ℕ} {q : ℕ → ℕ}, InFrequencyWindow ε r p n J q → ∀ j<J, W≤q j ∧ q j≤W^3 := by
  intro e ε
  have he : 0<(e:ℝ) := by exact_mod_cast windowExponent_pos h p
  have hε : ε=(e:ℝ)⁻¹ := by simp [e,ε,windowExponent,one_div]
  have hεp : 0<ε := hε ▸ inv_pos.mpr he
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^ε) atTop atTop := (tendsto_rpow_atTop hεp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (max 8 (2*W₀))] with n hn hlarge
  let u := (n:ℝ)^ε
  have hu : 8≤u := (le_max_left ..).trans hlarge
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near (by linarith : 1≤u) (by norm_num : (1:ℝ)<2)
  let W : ℕ := 2^m
  have hW : (W:ℝ)≤u := by simpa only [W,Nat.cast_pow,Nat.cast_ofNat] using hm
  have hW' : u≤2*(W:ℝ) := (le_of_lt hm').trans_eq (by simp [W,pow_succ,mul_comm])
  have h₄ : (4:ℝ)≤W := by linarith
  have hbig : W₀≤(W:ℝ) := by
    have h2 : 2*W₀≤u := (le_max_right 8 (2*W₀)).trans hlarge
    linarith
  have huE : u^e=(n:ℝ) := by
    dsimp only [u]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),hε,inv_mul_cancel₀ he.ne',Real.rpow_one]
  refine ⟨m,by exact_mod_cast h₄,hbig,?_,?_,?_⟩
  · exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg W) hW e).trans_eq huE
  · have h2 : u≤(W:ℝ)^2 := hW'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (Nat.cast_nonneg (α := ℝ) W)])
    have H := pow_le_pow_left₀ (by linarith : 0≤u) h2 e
    rw [huE,← pow_mul] at H; exact_mod_cast H
  · intro r J q hw j hj
    have hsq : (n:ℝ)^(2*ε)=u^2 := by dsimp only [u]; rw [mul_comm,Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    refine ⟨by exact_mod_cast hW.trans (hw.1 j hj).1,?_⟩
    have HH := (hw.1 j hj).2.1.trans_eq hsq
    have H := pow_le_pow_left₀ (by linarith : 0≤u) hW' 2
    exact_mod_cast HH.trans (H.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (sq_nonneg (W:ℝ))] : (2*(W:ℝ))^2≤(W:ℝ)^3))

theorem dyadic_grouping {m q : ℕ} (hW : 4≤2^m) (hq : 1≤q) (hq' : q≤(2^m)^3) :
    Nonempty (OffsetGrouping ((2^m)^11) q) := by
  let W : ℕ := 2^m
  obtain ⟨z,hz,hz'⟩ := exists_nat_pow_near (by omega : 1≤4*q) (by decide : 1<(2:ℕ))
  let D : ℕ := 2^(z+1)
  have hd : 4*q≤D := hz'.le
  have hd' : D≤8*q := by dsimp [D]; rw [pow_succ]; omega
  have hW₁ : 1≤W := by dsimp [W]; omega
  change q≤W^3 at hq'
  have hdV : D*3≤W^11 := by
    have hW₃ : 24≤W^3 := by have ht := Nat.pow_le_pow_left hW 3; norm_num at ht; exact le_trans (by decide) ht
    calc
      _ ≤ 24*W^3 := by omega
      _ ≤ W^3*W^3 := Nat.mul_le_mul_right _ hW₃
      _ = W^6 := by ring
      _ ≤ W^11 := Nat.pow_le_pow_right hW₁ (by decide)
  have hzV : z+1≤m*11 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by
    rw [pow_mul]; change D≤W^11; omega)
  let Q := 2^(m*11-(z+1))
  have hV : D*Q=W^11 := by dsimp only [D,Q,W]; rw [← pow_add,Nat.add_sub_of_le hzV,pow_mul]
  exact ⟨⟨D,Q,hV,hd,hd',by dsimp [D]; positivity,(Nat.le_of_mul_le_mul_left (hV.symm ▸ hdV) (by dsimp [D]; positivity))⟩⟩

theorem padded_window {r p n J W : ℕ} {ε : ℝ} (hr : 3≤r) (hJ : 0<J) (hW : 1≤W) {q : ℕ → ℕ}
    (hw : InFrequencyWindow ε r p n J q) (hb : ∀ j<J, W≤q j ∧ q j≤W^3) :
    ∃ Q : ℕ → ℕ, (∀ j, W≤Q j ∧ Q j≤W^3) ∧ (∀ j∈range J, Q j%2=p%2) ∧ (∀ j∈range J, Q j=q j) ∧ J≤W^3 ∧
      ∀ i∈range J, ∀ j∈range J, i<j → r*Q i≤Q j := by
  let Q j := q (if j<J then j else 0)
  have hQ (j) (hj : j<J) : Q j=q j := by simp only [Q,ite_eq_left hj]
  have hi (j) (hj : j<J) : 1≤q j := hW.trans (hb j hj).1
  have hs (i j : ℕ) (hj : j<J) (hij : i<j) : r*q i≤q j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : i=j
      · simpa only [he] using hw.2 j hj
      · exact (ih (by omega) (by omega)).trans ((Nat.le_mul_of_pos_left (q j) (by omega : 0<r)).trans (hw.2 j hj))
  have hind (j) (hj : j<J) : j+1≤q j := by
    induction j with
    | zero => exact hi 0 hj
    | succ j ih =>
      have ht := Nat.mul_le_mul_right (q j) hr
      have hg := hw.2 j hj
      have hd := ih (by omega)
      omega
  refine ⟨Q,fun j ↦ hb _ (by split_ifs <;> omega),fun j hj ↦ (hQ j (mem_range.mp hj)) ▸ (hw.1 j (mem_range.mp hj)).2.2,fun j hj ↦ hQ j (mem_range.mp hj),?_,?_⟩
  · have ht := hind (J-1) (by omega); have hu := (hb (J-1) (by omega)).2; omega
  · intro i hi j hj hij; rw [hQ i (mem_range.mp hi),hQ j (mem_range.mp hj)]
    exact hs i j (mem_range.mp hj) hij

end ShallowSobolev
