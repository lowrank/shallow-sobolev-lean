module

public import ShallowSobolev.CellSupport
public import ShallowSobolev.MixedProfile
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Angular words and offset derivatives of a lifted test -/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped Real ContDiff SchwartzMap InnerProductSpace

namespace ShallowSobolev

def joinSpace {h : ℕ} (x : Space h) (y : ℝ) : Space (h+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp y)

@[simp] theorem head_joinSpace {h : ℕ} (x : Space h) (y : ℝ) : chartHead h (joinSpace x y)=x := by
  ext i
  change Fin.snoc (α := fun _ ↦ ℝ) x.ofLp y i.castSucc=x i
  simp

@[simp] theorem last_joinSpace {h : ℕ} (x : Space h) (y : ℝ) : chartLast h (joinSpace x y)=y := by
  change Fin.snoc (α := fun _ ↦ ℝ) x.ofLp y (Fin.last h)=y; simp

theorem continuous_joinSpace (h : ℕ) : Continuous (fun v : Space h × ℝ ↦ joinSpace v.1 v.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [joinSpace] using (continuous_snd : Continuous (Prod.snd : Space h × ℝ → ℝ))
  · simpa [joinSpace,Function.comp_def] using (PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) j).comp (continuous_fst (X := Space h) (Y := ℝ))

def angularAxis {h : ℕ} (i : Fin h) : Space (h+1) := EuclideanSpace.single i.castSucc (1:ℝ)

def offsetAxis (h : ℕ) : Space (h+1) := EuclideanSpace.single (Fin.last h) (1:ℝ)

@[simp] theorem head_angularAxis {h : ℕ} (i : Fin h) : chartHead h (angularAxis i)=EuclideanSpace.single i (1:ℝ) := by
  ext j
  change (EuclideanSpace.single i.castSucc (1:ℝ)) j.castSucc=(EuclideanSpace.single i (1:ℝ)) j
  simp [EuclideanSpace.single,PiLp.single_apply]

@[simp] theorem last_angularAxis {h : ℕ} (i : Fin h) : chartLast h (angularAxis i)=0 := by
  change (EuclideanSpace.single i.castSucc (1:ℝ)) (Fin.last h)=0; simp [EuclideanSpace.single]

@[simp] theorem head_offsetAxis (h : ℕ) : chartHead h (offsetAxis h)=0 := by
  ext i
  change (EuclideanSpace.single (Fin.last h) (1:ℝ)) i.castSucc=0; simp [EuclideanSpace.single]

@[simp] theorem last_offsetAxis (h : ℕ) : chartLast h (offsetAxis h)=1 := by
  change (EuclideanSpace.single (Fin.last h) (1:ℝ)) (Fin.last h)=1; simp

def mixedWord {h : ℕ} (w : List (Fin h)) (b : ℕ) := w.map angularAxis ++ List.replicate b (offsetAxis h)

theorem mixedWord_bound {h t : ℕ} {K L A : ℝ} (hK : 0<K) (hL : K≤L) (w : List (Fin h)) (b : ℕ) (ht : w.length+b≤t)
    {f : Space (h+1) → ℂ} (hf : ContDiff ℝ ∞ f) (x : Space (h+1)) (H : BoundedJets (cellDirections h K L) t x f A) :
    ‖wordJet (mixedWord w b) f x‖≤K^w.length*L^b*A := by
  have hL' := hK.trans_le hL
  let a := w.map angularAxis
  let o := List.replicate b (offsetAxis h)
  let v := (a.map (fun e ↦ K⁻¹ • e)) ++ (o.map (fun e ↦ L⁻¹ • e))
  have hv : ∀ e∈v, e∈cellDirections h K L := by
    intro e he; rcases List.mem_append.mp he with ha|ho
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      have hn : ‖angularAxis i‖=1 := by simp [angularAxis]
      change ‖K⁻¹ • angularAxis i‖≤_ ∧ ‖chartHead h (K⁻¹ • angularAxis i)‖≤_ ∧ ‖chartLast h (K⁻¹ • angularAxis i)‖≤_
      simp [norm_smul,hn,abs_of_pos hK,inv_nonneg.mpr hL'.le]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ho
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hu
      have hn : ‖offsetAxis h‖=1 := by simp [offsetAxis]
      change ‖L⁻¹ • offsetAxis h‖≤_ ∧ ‖chartHead h (L⁻¹ • offsetAxis h)‖≤_ ∧ ‖chartLast h (L⁻¹ • offsetAxis h)‖≤_
      simp [norm_smul,hn,abs_of_pos hL',inv_anti₀ hK hL,inv_nonneg.mpr hK.le]
  have hvb := H v (by simpa [v,a,o] using ht) hv
  have hwa := wordJet_smooth a hf
  have he : wordJet v f x = K⁻¹^w.length • (L⁻¹^b • wordJet (mixedWord w b) f x) := by
    simp only [v,mixedWord,wordJet_append,wordJet_scale a _ hf,wordJet_smul _ _ hwa,wordJet_scale o _ hwa,a,o,List.length_map,List.length_replicate]
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hK.le) _),abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL'.le) _)] at hvb
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hvb (show 0≤K^w.length*L^b by positivity))
  simp only [inv_pow]
  field_simp

def angularWord {h : ℕ} : List (Fin h) → 𝓢(Space h,ℂ) → 𝓢(Space h,ℂ)
  | [], f => f
  | i::w, f => angularWord w (angularDerivative i f)

def tensorChart {h : ℕ} {ι : Type*} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ) (x : Space (h+1)) :=
  tensorProfile S f g (chartHead h x) (chartLast h x)

set_option maxHeartbeats 900000 in
theorem mixedWord_tensor {h : ℕ} {ι : Type*} (S : Finset ι) (f : ι → 𝓢(Space h,ℂ)) (g : ι → ℝ → ℂ)
    (hg : ∀ i∈S, ContDiff ℝ ∞ (g i)) (w : List (Fin h)) (b : ℕ) :
    wordJet (mixedWord w b) (tensorChart S f g)=tensorChart S (fun i ↦ angularWord w (f i)) (fun i ↦ iteratedDeriv b (g i)) := by
  let A := chartHead h
  let Y := chartLast h
  let term (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (z : Space (h+1)) := f (A z)*g (Y z)
  have hs (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (term f g) :=
    ((f.smooth _).comp A.contDiff).mul (hg.comp Y.contDiff)
  have hd (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (v z : Space (h+1)) :
      fderiv ℝ (term f g) z v=(fderiv ℝ (⇑f) (A z) (A v))*g (Y z)+f (A z)*fderiv ℝ g (Y z) (Y v) := by
    change fderiv ℝ (fun y ↦ (f ∘ A) y*(g ∘ Y) y) z v=_
    rw [fderiv_fun_mul (((f.smooth ⊤).comp A.contDiff).differentiable (by simp) z) ((hg.comp Y.contDiff).differentiable (by simp) z),
      fderiv_comp z (f.differentiableAt) A.differentiableAt,fderiv_comp z (hg.differentiable (by simp) _) Y.differentiableAt,A.fderiv,Y.fderiv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply]; ring
  have ha (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (i : Fin h) :
      (fun z ↦ fderiv ℝ (term f g) z (angularAxis i))=term (angularDerivative i f) g := by
    funext z; simp only [hd f g hg,A,Y,head_angularAxis,last_angularAxis,map_zero,mul_zero,add_zero]; rfl
  have ho (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
      (fun z ↦ fderiv ℝ (term f g) z (offsetAxis h))=term f (deriv g) := by
    funext z; simp only [hd f g hg,A,Y,head_offsetAxis,last_offsetAxis,map_zero,zero_mul,zero_add]; rfl
  have hwa (f : 𝓢(Space h,ℂ)) (i : ι) (hi : i∈S) : wordJet (w.map angularAxis) (term f (g i))=term (angularWord w f) (g i) := by
    induction w generalizing f with
    | nil => rfl
    | cons j w ih => simp only [List.map_cons,wordJet,ha f (g i) (hg i hi),angularWord,ih]
  have hwo (f : 𝓢(Space h,ℂ)) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
      wordJet (List.replicate b (offsetAxis h)) (term f g)=term f (iteratedDeriv b g) := by
    induction b generalizing g with
    | zero => simp [wordJet]
    | succ b ih =>
      rw [List.replicate_succ,wordJet,ho f g hg,ih _ ((contDiff_infty_iff_deriv.mp hg).2),iteratedDeriv_succ']
  change wordJet _ (fun z ↦ ∑ i∈S, term (f i) (g i) z)=_
  rw [wordJet_sum S _ (fun i hi ↦ hs (f i) (g i) (hg i hi))]
  funext z; apply sum_congr rfl; intro i hi
  rw [mixedWord,wordJet_append,hwa _ i hi,hwo _ _ (hg i hi)]

end ShallowSobolev
