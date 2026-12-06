module

public import ShallowSobolev.NodeFlatness

/-! # Mixed directional derivatives at a point

The angular and offset coordinates of an interpolation cell have different
scales. Taking the derivatives along scaled coordinate vectors retains
both scales in the product rule, including the extra zero of the mask
at a heavy cell.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace ShallowSobolev

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def wordJet : List E → (E → F) → E → F
  | [], f => f
  | v::w, f => wordJet w (fun x ↦ fderiv ℝ f x v)

theorem wordJet_smooth (w : List E) {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wordJet w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons v w ih => exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem wordJet_support (w : List E) (f : E → F) : tsupport (wordJet w f) ⊆ tsupport f := by
  induction w generalizing f with
  | nil => exact Subset.rfl
  | cons v w ih => exact (ih _).trans (tsupport_fderiv_apply_subset ℝ v)

theorem wordJet_add (w : List E) {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    wordJet w (fun x ↦ f x+g x) = fun x ↦ wordJet w f x+wordJet w g x := by
  induction w generalizing f g with
  | nil => rfl
  | cons v w ih =>
    simp only [wordJet]
    have he (x : E) : fderiv ℝ (fun y ↦ f y+g y) x v=fderiv ℝ f x v+fderiv ℝ g x v := by
      rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    simp only [he]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

theorem wordJet_comp_left (w : List E) (T : F →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    wordJet w (T ∘ f)=T ∘ wordJet w f := by
  induction w generalizing f with
  | nil => rfl
  | cons v w ih =>
    simp only [wordJet]
    have he (x : E) : fderiv ℝ (T ∘ f) x v=T (fderiv ℝ f x v) := by
      rw [fderiv_comp x T.differentiableAt (hf.differentiable (by simp) x),T.fderiv]; rfl
    simp only [he]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem wordJet_comp_right (w : List E) (T : E →L[ℝ] F) {f : F → G} (hf : ContDiff ℝ ∞ f) :
    wordJet w (f ∘ T)=wordJet (w.map T) f ∘ T := by
  induction w generalizing f with
  | nil => rfl
  | cons v w ih =>
    simp only [wordJet,List.map_cons]
    have he (x : E) : fderiv ℝ (f ∘ T) x v=fderiv ℝ f (T x) (T v) := by
      rw [fderiv_comp x (hf.differentiable (by simp) _) T.differentiableAt,T.fderiv]; rfl
    simp only [he]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem wordJet_append (v w : List E) (f : E → F) :
    wordJet (v++w) f=wordJet w (wordJet v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons x v ih => exact ih _

theorem wordJet_smul (w : List E) (c : ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    wordJet w (fun x ↦ c • f x)=fun x ↦ c • wordJet w f x :=
  wordJet_comp_left w (c • ContinuousLinearMap.id ℝ F) hf

theorem wordJet_scale (w : List E) (c : ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    wordJet (w.map (fun v ↦ c • v)) f=fun x ↦ c^w.length • wordJet w f x := by
  induction w generalizing f with
  | nil => simp [wordJet]
  | cons v w ih =>
    have Hd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    simp only [List.map_cons,wordJet,map_smul,List.length_cons,wordJet_smul _ c Hd,ih Hd,pow_succ',mul_smul]

theorem wordJet_zero (w : List E) : wordJet w (fun _ : E ↦ (0:F))=0 := by
  induction w with
  | nil => rfl
  | cons v w ih => simpa only [wordJet,fderiv_const_apply,zero_apply] using ih

theorem wordJet_sum {ι : Type*} (S : Finset ι) (f : ι → E → F) (hf : ∀ i∈S, ContDiff ℝ ∞ (f i)) (w : List E) :
    wordJet w (fun x ↦ ∑ i∈S, f i x)=fun x ↦ ∑ i∈S, wordJet w (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,wordJet_zero]; rfl
  | @insert i S hi ih =>
    have hS (j) (hj : j∈S) := hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi,wordJet_add w (hf i (by simp)) (ContDiff.sum hS),ih hS]

theorem norm_wordJet_le (w : List E) {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    ‖wordJet w f x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖*(w.map (fun v ↦ ‖v‖)).prod := by
  induction w generalizing f with
  | nil => simp [wordJet,norm_iteratedFDeriv_zero]
  | cons v w ih =>
    have hD := hf.fderiv_right (m := ∞) (by simp)
    have HD : ‖iteratedFDeriv ℝ w.length (fun y ↦ fderiv ℝ f y v) x‖≤
        ‖iteratedFDeriv ℝ (w.length+1) f x‖*‖v‖ := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro u
      rw [iteratedFDeriv_clm_apply_const_apply hD (by simp)]
      apply (ContinuousLinearMap.le_opNorm _ v).trans
      have H := (iteratedFDeriv ℝ w.length (fderiv ℝ f) x).le_opNorm u
      rw [norm_iteratedFDeriv_fderiv] at H
      exact (mul_le_mul_of_nonneg_right H (norm_nonneg _)).trans_eq (by ring)
    refine (ih (hD.clm_apply contDiff_const)).trans ?_
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right HD (List.prod_nonneg (by simp))

/-- Simultaneous bounds for every derivative of length at most n taken
along the specified directions. -/
def BoundedJets (D : Set E) (n : ℕ) (x : E) (f : E → F) (A : ℝ) : Prop :=
  ∀ w : List E, w.length≤n → (∀ v∈w, v∈D) → ‖wordJet w f x‖≤A

theorem boundedJets_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Set E) (n : ℕ) (x : E) (T : E →L[ℝ] F) {f : F → H} (hf : ContDiff ℝ ∞ f)
    {A M : ℝ} (hM : 0<M) (hT : ∀ v∈D, ‖T v‖≤M⁻¹)
    (h : ∀ b≤n, ‖iteratedFDeriv ℝ b f (T x)‖≤A*M^b) : BoundedJets D n x (f ∘ T) A := by
  intro w hw hd
  rw [wordJet_comp_right w T hf,Function.comp_apply]
  apply (norm_wordJet_le (w.map T) hf _).trans
  simp only [List.map_map]
  have hprod (l : List E) (hl : ∀ v∈l, v∈D) :
      (l.map (fun v ↦ ‖T v‖)).prod≤(M⁻¹)^l.length := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      exact mul_le_mul (hT v (hl v (by simp))) (ih (fun v hv ↦ hl v (by simp [hv])))
        (List.prod_nonneg (by simp)) (inv_nonneg.mpr hM.le)
  have hA : 0≤A := by simpa only [pow_zero,mul_one] using (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have hn := (h (w.map T).length (by simpa using hw)).trans_eq (show A*M^(w.map T).length=A*M^w.length by rw [List.length_map])
  calc
    _ ≤ A*M^w.length*(M⁻¹)^w.length := mul_le_mul hn (hprod w hd) (List.prod_nonneg (by simp)) (by positivity)
    _ = A := by rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hM.ne',one_pow,mul_one]

theorem boundedJets_mul {D : Set E} {n : ℕ} {x : E} {f g : E → ℂ} {A B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hA : 0≤A) (hB : 0≤B)
    (ha : BoundedJets D n x f A) (hb : BoundedJets D n x g B) :
    BoundedJets D n x (fun y ↦ f y*g y) (2^n*A*B) := by
  have H (w : List E) : ∀ (f g : E → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      BoundedJets D w.length x f A → BoundedJets D w.length x g B →
      (∀ v∈w, v∈D) → ‖wordJet w (fun y ↦ f y*g y) x‖≤2^w.length*A*B := by
    induction w with
    | nil =>
      intro f g _ _ Hf Hg _
      simpa [wordJet] using mul_le_mul (Hf [] (by simp) (by simp)) (Hg [] (by simp) (by simp)) (norm_nonneg _) hA
    | cons v w ih =>
      intro f g hf hg Hf Hg hd
      let df (y : E) := fderiv ℝ f y v
      let dg (y : E) := fderiv ℝ g y v
      have hdf : ContDiff ℝ ∞ df := (hf.fderiv_right (by simp)).clm_apply contDiff_const
      have hdg : ContDiff ℝ ∞ dg := (hg.fderiv_right (by simp)).clm_apply contDiff_const
      have hdv := hd v (by simp)
      have hdw (t : E) (ht : t∈w) := hd t (by simp [ht])
      have H₁ := ih df g hdf hg
        (fun l hl hv ↦ Hf (v::l) (by simpa) (by simpa using And.intro hdv hv))
        (fun l hl hv ↦ Hg l (by simp only [List.length_cons]; omega) hv) hdw
      have H₂ := ih f dg hf hdg
        (fun l hl hv ↦ Hf l (by simp only [List.length_cons]; omega) hv)
        (fun l hl hv ↦ Hg (v::l) (by simpa) (by simpa using And.intro hdv hv)) hdw
      have he (y : E) : fderiv ℝ (fun z ↦ f z*g z) y v=df y*g y+f y*dg y := by
        rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
        simp [df,dg,mul_comm,add_comm]
      simp only [wordJet,he,wordJet_add w (hdf.mul hg) (hf.mul hdg),List.length_cons]
      exact (norm_add_le ..).trans ((add_le_add H₁ H₂).trans_eq (by rw [pow_succ]; ring))
  intro w hw hd
  exact (H w f g hf hg (fun l hl ↦ ha l (hl.trans hw)) (fun l hl ↦ hb l (hl.trans hw)) hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hw) hA) hB)

end ShallowSobolev
