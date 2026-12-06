module

public import ShallowSobolev.ScaledLeakage

/-! # Size of the cell budget in the critical window -/

@[expose] public noncomputable section

open Finset Set MeasureTheory
open scoped Real

namespace ShallowSobolev

theorem window_weights {h p W J r : ℕ} (hh : 1≤h) (hp : 2≤p) (hW : 1≤W) (hJ : J≤W^3) (hr : 3≤r)
    (q : ℕ → ℕ) (hq : ∀ j, W≤q j ∧ q j≤W^3) (hsep : ∀ i∈range J, ∀ j∈range J, i<j → r*q i≤q j) :
    let β := (h:ℝ)*((p:ℝ)-1/2)
    let x := fun j ↦ (q j:ℝ)^h
    let γ := fun j ↦ (q j:ℝ)^β
    (∀ j, 0<x j ∧ 1≤γ j ∧ (x j)^((p:ℝ)-1/2)=γ j) ∧
    (∀ i∈range J, ∀ j∈range J, i<j → 2*x i≤x j ∧ r*γ i≤γ j) ∧
    (∑ j∈range J, γ j)≤(W:ℝ)^(weightDegree h p) := by
  intro β x γ
  have hh' : (1:ℝ)≤h := by exact_mod_cast hh
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have hβ : 1≤β := by dsimp only [β]; nlinarith [mul_nonneg (sub_nonneg.mpr hh') (by linarith : 0≤(p:ℝ)-1/2-1)]
  have hg (j) : (1:ℝ)≤q j := by exact_mod_cast hW.trans (hq j).1
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  have powsep (a : ℝ) (ha : 1≤a) {i j : ℕ} (hij : r*q i≤q j) :
      (r:ℝ)*(q i:ℝ)^a≤(q j:ℝ)^a := by
    have hpos : (1:ℝ)≤r := by exact_mod_cast (by omega : 1≤r)
    have hb := Real.rpow_le_rpow_of_exponent_le hpos ha
    rw [Real.rpow_one] at hb
    apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) (by linarith)
  refine ⟨fun j ↦ ⟨pow_pos (zero_lt_one.trans_le (hg j)) _,Real.one_le_rpow (hg j) (by linarith),?_⟩,?_,?_⟩
  · dsimp only [x,γ,β]; rw [Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  · intro i hi j hj hij
    have H := powsep (h:ℝ) hh' (hsep i hi j hj hij)
    rw [Real.rpow_natCast,Real.rpow_natCast] at H
    exact ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2≤r) : (2:ℝ)≤r) (pow_nonneg (Nat.cast_nonneg _) _)).trans H,
      powsep β hβ (hsep i hi j hj hij)⟩
  · have htop (i) : γ i≤(W:ℝ)^(3*(h*p)) := by
      have he : β≤(h*p:ℕ) := by dsimp only [β]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) h]
      apply (Real.rpow_le_rpow_of_exponent_le (hg i) he).trans
      rw [Real.rpow_natCast,pow_mul (W:ℝ) 3]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hq i).2) _
    apply (sum_le_sum (fun i (_ : i∈range J) ↦ htop i)).trans
    simp only [sum_const,card_range,nsmul_eq_mul]
    calc
      _ ≤ (W:ℝ)^3*(W:ℝ)^(3*(h*p)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; dsimp only [weightDegree]; omega

private theorem budget_degree (h p : ℕ) : 5*h+2*(11*p+weightDegree h p)+3≤windowExponent h p := by
  dsimp only [weightDegree,windowExponent]; ring_nf; omega

theorem scale_budget {h p l t W n J : ℕ} (hp : 2≤p) (hW : 4≤W) (hN : 2^(h+2)≤W)
    (hn₀ : W^windowExponent h p≤n) (hn₁ : n≤W^(2*windowExponent h p)) (hJ₀ : 0<J) (hJ : J≤W^3)
    {lam S : ℝ} (hs : 0≤S) (hs' : S≤(W:ℝ)^weightDegree h p) :
    let N := 2^(h+2)*n
    let B := lam*((n:ℝ)/J)
    let x := (W:ℝ)
    let R := gridOrder h p l t
    let C := 8+8*lam^(2*p-1)*(2^(h+1)*2^(h+2):ℕ)
    2*(x^5)^h*((x^11)^p*S+(x^11*N)^p*(1/x)^(R-(l+p))*S)^2+8*B^(2*p-1)*(2^(h+1)*N:ℕ)≤
      C*((J:ℝ)*((n:ℝ)/J)^(2*p)) := by
  intro N B x R C
  let e := windowExponent h p
  let g := weightDegree h p
  have hx : 1≤x := by dsimp only [x]; exact_mod_cast (by omega : 1≤W)
  have hxp := zero_lt_one.trans_le hx
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ₀
  have hJ' : (J:ℝ)≤x^3 := by dsimp only [x]; exact_mod_cast hJ
  have hn' : x^e≤n := by dsimp only [x,e]; exact_mod_cast hn₀
  have hN' : (N:ℝ)≤x^(2*e+1) := by
    dsimp only [N]; push_cast; rw [pow_succ]
    calc
      _ ≤ x*x^(2*e) := mul_le_mul (by dsimp [x]; exact_mod_cast hN) (by dsimp [x,e]; exact_mod_cast hn₁) (Nat.cast_nonneg _) hxp.le
      _ = _ := mul_comm ..
  have hheavy : (x^11*N)^p*(1/x)^(R-(l+p))*S≤1 := by
    calc
      _ ≤ (x^11*x^(2*e+1))^p*(1/x)^(R-(l+p))*x^g := by gcongr
      _ = x^((11+(2*e+1))*p+g)*(1/x)^(R-(l+p)) := by rw [pow_add x ((11+(2*e+1))*p),pow_mul,pow_add]; ring
      _ ≤ 1/x^0 := pow_div_gain hx (by dsimp only [e,g,R,gridOrder]; rw [show 11+(2*windowExponent h p+1)=12+2*windowExponent h p by omega]; omega)
      _ = 1 := by simp
  have hmain : (x^11)^p*S≤x^(11*p+g) := by rw [pow_add,pow_mul]; gcongr
  have h1 := one_le_pow₀ hx (n := 11*p+g)
  let a := 5*h+2*(11*p+g)
  have hfirst : 2*(x^5)^h*((x^11)^p*S+(x^11*N)^p*(1/x)^(R-(l+p))*S)^2≤8*x^a := by
    calc
      _ ≤ 2*(x^5)^h*(2*x^(11*p+g))^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity); linarith
      _ = _ := by dsimp only [a]; rw [pow_add x (5*h),pow_mul,mul_comm 2 (11*p+g),pow_mul]; ring
  have he : a+3≤e := budget_degree h p
  have hjn : x^a≤(n:ℝ)/J := by
    apply (le_div_iff₀ hj).mpr
    exact (mul_le_mul_of_nonneg_left hJ' (pow_nonneg hxp.le _)).trans ((pow_add x a 3).symm.le.trans ((pow_le_pow_right₀ hx he).trans hn'))
  let v := (n:ℝ)/J
  have hv : 1≤v := (one_le_pow₀ hx).trans hjn
  have hvp : v≤v^(2*p) := by simpa only [pow_one] using pow_le_pow_right₀ hv (show 1≤2*p by omega)
  have hrate : x^a≤J*v^(2*p) := hjn.trans (hvp.trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hv) _) (by exact_mod_cast hJ₀ : (1:ℝ)≤J)))
  have hlight : 8*B^(2*p-1)*(2^(h+1)*N:ℕ)=(8*lam^(2*p-1)*(2^(h+1)*2^(h+2):ℕ))*((J:ℝ)*v^(2*p)) := by
    have hn : (n:ℝ)=J*v := by dsimp only [v]; field_simp
    have hpow : v^(2*p)=v^(2*p-1)*v := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    dsimp only [B,N]; push_cast; change 8*(lam*v)^(2*p-1)*_=_
    rw [mul_pow,hn,hpow]; ring
  rw [hlight,show C=8+8*lam^(2*p-1)*(2^(h+1)*2^(h+2):ℕ) from rfl,add_mul]
  exact add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left hrate (by norm_num))) (le_refl _)

end ShallowSobolev
