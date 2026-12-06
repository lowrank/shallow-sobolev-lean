module

public import ShallowSobolev.GridBudget

/-! # The total squared cell amplitude of the common test

A vacant cell pays only for its partition window. In a nonempty cell
the light frequencies pay the geometric occupancy budget. Every heavy
frequency carries the same upper bound for the remaining mask factor.
-/

@[expose] public noncomputable section

open Set Finset
open scoped Real Classical

namespace ShallowSobolev

theorem combined_grid_budget {h K V N : ℕ} [NeZero K] [NeZero V] (hN : 1≤N)
    (θ : Fin N → Fin h → ℝ) (y : Fin N → ℝ) (p : ℕ) (hp : 2≤p)
    (I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j∈I, 0<x j)
    (hsep : ∀ i∈I, ∀ j∈I, i<j → 2*x i≤x j) {B δ : ℝ} (hB : 0<B) (hδ : 0≤δ) :
    let occ := fun C : GridCell h K V ↦ (cellNodes θ y C).card
    let H := fun j ↦ heavyCells occ (B/(V*x j))
    let c := fun j ↦ (x j)^((p:ℝ)-1/2)
    let S := ∑ j∈I, c j
    let A := fun C ↦ ∑ j∈I, c j*(((V:ℝ)*max 1 (occ C:ℝ))^p*(if C∈H j then δ else 1))
    (∑ C : GridCell h K V, (A C)^2)/(V:ℝ) ≤
      2*(K:ℝ)^h*((V:ℝ)^p*S+((V:ℝ)*N)^p*δ*S)^2+
      8*B^(2*p-1)*(2^(h+1)*N:ℕ) := by
  let occ := fun C : GridCell h K V ↦ (cellNodes θ y C).card
  let Hv := fun j ↦ heavyCells occ (B/(V*x j))
  let c := fun j ↦ (x j)^((p:ℝ)-1/2)
  let S := ∑ j∈I, c j
  let light (C : GridCell h K V) := ∑ j∈I.filter (fun j ↦ (occ C:ℝ)≤B/(V*x j)), c j
  let v := (V:ℝ)
  let E := v^p*S+(v*N)^p*δ*S
  let A (C : GridCell h K V) := ∑ j∈I, c j*((v*max 1 (occ C:ℝ))^p*(if C∈Hv j then δ else 1))
  have hv : 0<v := by dsimp [v]; exact_mod_cast NeZero.pos V
  have hc (j) (hj : j∈I) : 0≤c j := Real.rpow_nonneg (hx j hj).le _
  have hS : 0≤S := sum_nonneg hc
  have hE : 0≤E := by dsimp [E]; positivity
  have hlight (C) : 0≤light C := sum_nonneg (fun j hj ↦ hc j (mem_filter.mp hj).1)
  have hA (C) : 0≤A C := sum_nonneg (fun j hj ↦ mul_nonneg (hc j hj)
    (mul_nonneg (pow_nonneg (mul_nonneg hv.le (zero_le_one.trans (le_max_left ..))) _) (by split <;> positivity)))
  have htotal := (grid_cell_budget (K := K) (V := V) θ y p hp I x hx hsep hB).2
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hC (C : GridCell h K V) : (occ C:ℝ)≤N := by exact_mod_cast (show occ C≤N from (cellNodes θ y C).card_le_univ.trans_eq (Fintype.card_fin N))
  have hbound (C : GridCell h K V) : A C≤E+(v*occ C)^p*light C := by
    let T := I.filter (fun j ↦ (occ C:ℝ)≤B/(V*x j))
    let D := (v*max 1 (occ C:ℝ))^p
    have hD : 0≤D := pow_nonneg (mul_nonneg hv.le (zero_le_one.trans (le_max_left ..))) _
    have hDN : D≤(v*N)^p := pow_le_pow_left₀ (mul_nonneg hv.le (zero_le_one.trans (le_max_left ..)))
      (mul_le_mul_of_nonneg_left (max_le hN₁ (hC C)) hv.le) p
    have hterm (j) (hj : j∈I) : c j*(D*(if C∈Hv j then δ else 1))≤
        (if (occ C:ℝ)≤B/(V*x j) then D*c j else 0)+(v*N)^p*δ*c j := by
      by_cases h : (occ C:ℝ)≤B/(V*x j)
      · have hn : C∉Hv j := fun hmem ↦ h.not_gt (mem_filter.mp hmem).2
        rw [ite_eq_right hn,ite_eq_left h,mul_one,mul_comm (c j)]; exact le_add_of_nonneg_right (by positivity [hc j hj])
      · have hm : C∈Hv j := mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩
        rw [ite_eq_left hm,ite_eq_right h,zero_add,mul_comm (c j)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDN hδ) (hc j hj)
    have H₁ := sum_le_sum (s := I) (fun j hj ↦ hterm j hj)
    rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum] at H₁
    change A C≤D*light C+(v*N)^p*δ*S at H₁
    apply H₁.trans
    by_cases ho : occ C=0
    · have hLS : light C≤S := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j hj _ ↦ hc j hj)
      have hd : D=v^p := by simp [D,ho]
      rw [hd,ho,Nat.cast_zero,mul_zero,zero_pow (by omega : p≠0),zero_mul,add_zero]
      dsimp only [E]; exact add_le_add (mul_le_mul_of_nonneg_left hLS (pow_nonneg hv.le _)) le_rfl
    · have hd : D=(v*occ C)^p := by dsimp only [D]; rw [show max 1 (occ C:ℝ)=(occ C:ℝ) from max_eq_right (by exact_mod_cast Nat.pos_of_ne_zero ho)]
      rw [hd]; dsimp only [E]; linarith [mul_nonneg (pow_nonneg hv.le p) hS]
  have he (C) : (A C)^2≤2*E^2+2*v*(v^(2*p-1)*(occ C:ℝ)^(2*p)*(light C)^2) := by
    apply (pow_le_pow_left₀ (hA C) (hbound C) 2).trans
    have hpow : ((v*occ C)^p*light C)^2=v*(v^(2*p-1)*(occ C:ℝ)^(2*p)*(light C)^2) := by
      rw [mul_pow,← pow_mul,mul_pow,show p*2=2*p by omega]
      have hvp : v^(2*p)=v*v^(2*p-1) := calc
        _ = v^((2*p-1)+1) := by congr 1; omega
        _ = _ := pow_succ' ..
      rw [hvp]; ring
    have H := sq_nonneg (E-(v*occ C)^p*light C)
    nlinarith only [H,hpow]
  have H₁ := sum_le_sum (s := (univ : Finset (GridCell h K V))) (fun C _ ↦ he C)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    nsmul_eq_mul,← mul_sum,Nat.cast_mul,Nat.cast_pow] at H₁
  change (∑ C, (A C)^2)/v≤_
  apply (div_le_iff₀ hv).mpr
  apply H₁.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left htotal (by positivity : 0≤2*v)) _).trans_eq
  dsimp only [E,v,S,c]; ring

end ShallowSobolev
