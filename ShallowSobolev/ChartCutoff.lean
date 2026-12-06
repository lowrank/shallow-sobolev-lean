module

public import ShallowSobolev.GridTest
public import ShallowSobolev.DiagonalResponse

/-! # A chart cutoff with positive diagonal mass

A product of grid windows is supported strictly inside the angular chart
and equals one at the normal along the last coordinate. Reflection preserves
positivity of its average. The signed average of a carrier of the correct
parity factors into this angular average and the original offset cosine.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real ComplexConjugate ContDiff

namespace ShallowSobolev

def angularCutoff (h : ℕ) : C(UnitAddTorus (Fin h),ℝ) :=
  ⟨fun θ ↦ ∏ i, circleGrid 4 (1 : ZMod 4) (θ i), continuous_finsetProd _ fun i _ ↦
    (circleGrid 4 (1 : ZMod 4)).continuous.comp (continuous_apply i)⟩

def chartCutoff (h : ℕ) (x : Space h) : ℝ := ∏ i, gridWindow (4*x i-1)

theorem chartCutoff_smooth (h : ℕ) : ContDiff ℝ ∞ (chartCutoff h) :=
  by
    apply contDiff_prod; intro i _
    have hc : ContDiff ℝ ∞ (fun x : Space h ↦ x i) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin h ↦ ℝ) i).contDiff
    exact gridWindow_smooth.comp ((contDiff_const.mul hc).sub contDiff_const)

theorem chartCutoff_support (h : ℕ) : tsupport (chartCutoff h) ⊆
    {x : Space h | ∀ i, x i ∈ Icc (1/16:ℝ) (7/16)} := by
  apply closure_minimal
  · intro x hx i
    have ht : gridWindow (4*x i-1)≠0 := fun he ↦ hx (prod_eq_zero (mem_univ i) he)
    have H := gridWindow_support (subset_tsupport _ ht)
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  · rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i : Fin h ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin h ↦ ℝ) i))

theorem chartCutoff_cube (h : ℕ) : tsupport (chartCutoff h) ⊆ physicalCube h 1 := by
  intro x hx i; have H := chartCutoff_support h hx i
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

private theorem unit_grid_chart {u : ℝ} (hu : u∈Ioc (-(1/2:ℝ)) (1/2)) :
    gridPartition 4 1 u=gridWindow (4*u-1) := by
  rw [gridPartition_lift (by decide : 3≤4)]
  simp only [show (1:ZMod 4).val=1 by decide,Nat.cast_one,Nat.cast_ofNat,localOffset]
  by_cases h : 0≤u-1/4+1/2
  · have hf : ⌊u-1/4+1/2⌋=0 := Int.floor_eq_zero_iff.mpr ⟨h,by linarith [hu.2]⟩
    rw [hf]; congr 1; push_cast; ring
  · have hf : ⌊u-1/4+1/2⌋= -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hu.1],by push_cast; linarith⟩
    have hz {v : ℝ} (hh : v< -(3/4) ∨ 3/4<v) : gridWindow v=0 := by
      apply image_eq_zero_of_notMem_tsupport; intro hv
      have H := gridWindow_support hv; rcases hh with hh|hh <;> linarith [H.1,H.2]
    rw [hf]; push_cast
    rw [hz (Or.inr (by linarith [hu.1])),hz (Or.inl (by linarith))]

theorem angularCutoff_chart (h : ℕ) (θ : UnitAddTorus (Fin h)) :
    angularCutoff h θ=chartCutoff h (fromTorus 1 θ) := by
  unfold angularCutoff chartCutoff
  change (∏ i, circleGrid 4 1 (θ i))= _
  apply prod_congr rfl; intro i _
  let u := centeredPosition (θ i)
  have he : (u:UnitAddCircle)=θ i := AddCircle.coe_equivIoc
  have hu : u∈Ioc (-(1/2:ℝ)) (1/2) := by
    have H := (AddCircle.equivIoc 1 (-(1/2:ℝ)) (θ i)).property
    change u∈Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) at H
    exact ⟨H.1,by linarith [H.2]⟩
  change circleGrid 4 1 (θ i)=gridWindow (4*(1*u)-1)
  rw [← he,one_mul]; exact unit_grid_chart hu

theorem angularCutoff_bounds (h : ℕ) (θ : UnitAddTorus (Fin h)) :
    0≤angularCutoff h θ ∧ angularCutoff h θ≤1 := by
  rw [angularCutoff_chart]
  exact ⟨prod_nonneg fun _ _ ↦ (gridWindow_bounds _).1,
    (prod_le_prod₀ (fun i _ ↦ (gridWindow_bounds _).1) (fun i _ ↦ (gridWindow_bounds _).2)).trans_eq (by simp)⟩

def angularOrbit {h : ℕ} (b : C(UnitAddTorus (Fin h),ℝ)) (θ : UnitAddTorus (Fin h)) : ℝ :=
  orbitAverage (fun x ↦ b (angularPart x)) (angleOffset θ 0)

private theorem angularPart_reflected {h : ℕ} (g : NodeSymmetry (h+1)) (θ : UnitAddTorus (Fin h))
    (t : UnitAddCircle) : angularPart (reflectedPoint g (angleOffset θ t))=
      angularPart (reflectedPoint g (angleOffset θ 0)) := by
  funext i; simp only [angularPart,reflectedPoint,angleOffset,← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]

private theorem carrier_sign (p q : ℕ) (hp : q%2=p%2) (e t : Bool) (x : UnitAddCircle) :
    (if t then (-1:ℝ)^p else 1)*(fourier (q:ℤ) ((if e then -x else x)+(if t then ((1/2:ℝ):UnitAddCircle) else 0))).re =
      (fourier (q:ℤ) x).re := by
  have hn : fourier (q:ℤ) (-x)=conj (fourier (q:ℤ) x) := by simp only [fourier_apply,smul_neg,fourier_neg']
  have hpow : (-1:ℝ)^p*(-1)^q=1 := by rw [← pow_add,neg_one_pow_eq_pow_mod_two,show (p+q)%2=0 by omega,pow_zero]
  have hhalf : fourier (q:ℤ) ((1/2:ℝ):UnitAddCircle)=(((-1:ℝ)^q:ℝ):ℂ) := by rw [fourier_half]; push_cast; rfl
  cases t <;> cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,one_mul,
    fourier_point_add,hn,Complex.conj_re,hhalf,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  all_goals linear_combination (fourier (q:ℤ) x).re*hpow

theorem signed_angular_carrier {h : ℕ} (p q : ℕ) (hp : q%2=p%2) (b : C(UnitAddTorus (Fin h),ℝ))
    (θ : UnitAddTorus (Fin h)) (t : UnitAddCircle) :
    signedOrbitAverage p (fun x ↦ b (angularPart x)*(fourier (q:ℤ) (x (Fin.last h))).re) (angleOffset θ t)=
      angularOrbit b θ*(fourier (q:ℤ) t).re := by
  simp only [signedOrbitAverage,angularOrbit,orbitAverage,smul_eq_mul]
  rw [mul_assoc,Finset.sum_mul]; congr 1
  apply sum_congr rfl; intro g _
  rw [angularPart_reflected g θ t]
  have he : (if g.2 then (-1:ℝ)^p else 1)*(fourier (q:ℤ) (reflectedPoint g (angleOffset θ t) (Fin.last h))).re =
      (fourier (q:ℤ) t).re := by
    simpa only [reflectedPoint,angleOffset,Fin.insertNth_apply_same] using carrier_sign p q hp (g.1 (Fin.last h)) g.2 t
  linear_combination (b (angularPart (reflectedPoint g (angleOffset θ 0))))*he

theorem angularOrbit_continuous {h : ℕ} (b : C(UnitAddTorus (Fin h),ℝ)) : Continuous (angularOrbit b) :=
  (orbitAverage_continuous (b.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc))).comp
    ((continuous_angleOffset h).comp (continuous_id.prodMk continuous_const))

def chartMass (h : ℕ) : ℝ :=
  ∫ u : UnitNormal h, lastAngularWindow u*angularOrbit (angularCutoff h) (sphereAngles u)
    ∂(volume : Measure (Space (h+1))).toSphere

theorem chartMass_pos (h : ℕ) : 0<chartMass h := by
  let v := EuclideanSpace.single (Fin.last h) (1:ℝ)
  let u : UnitNormal h := ⟨v,mem_sphere_zero_iff_norm.mpr (by simp [v,EuclideanSpace.single])⟩
  have ha (θ : UnitAddTorus (Fin h)) : 0≤angularOrbit (angularCutoff h) θ :=
    mul_nonneg (by positivity) (sum_nonneg (fun g _ ↦ (angularCutoff_bounds h _).1))
  have hc : Continuous (sphereAngles (h := h)) := continuous_pi (fun i ↦ continuous_unitAngle.comp
    ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val))
  have hl : Continuous (lastAngularWindow (h := h)) :=
    ((PiLp.continuous_apply 2 _ (Fin.last h)).comp continuous_subtype_val).pow 2
  apply (hl.mul ((angularOrbit_continuous _).comp hc)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := u) (HasCompactSupport.of_compactSpace _)
  · exact fun t ↦ mul_nonneg (sq_nonneg _) (ha _)
  · have hg := (show 0<Fintype.card (NodeSymmetry (h+1)) from Fintype.card_pos)
    have hp : 0<angularOrbit (angularCutoff h) (sphereAngles u) := by
      apply mul_pos (inv_pos.mpr (by exact_mod_cast hg))
      apply sum_pos' (fun g _ ↦ (angularCutoff_bounds h _).1)
      let g : NodeSymmetry (h+1) := (fun _ ↦ false,false)
      refine ⟨g,mem_univ _,?_⟩
      have h₁ : sphereAngles u=(fun _ ↦ ((1/4:ℝ):UnitAddCircle)) := by
        funext i
        have hv : u.val i.castSucc=0 := by simp [u,v,EuclideanSpace.single,Fin.castSucc_ne_last]
        change unitAngle (u.val i.castSucc)=_
        rw [hv,unitAngle,Real.arccos_zero]
        congr 1; field_simp; norm_num
      rw [h₁]
      have he : angularPart (reflectedPoint g (angleOffset (fun _ : Fin h ↦ ((1/4:ℝ):UnitAddCircle)) 0))=
          fun _ ↦ ((1/4:ℝ):UnitAddCircle) := by
        funext i
        change (if false=true then -_ else angleOffset (fun _ : Fin h ↦ ((1/4:ℝ):UnitAddCircle)) 0 i.castSucc)
          +(if false=true then _ else 0)=_
        simp only [Bool.false_eq_true,ite_false,add_zero,angleOffset,← Fin.succAbove_last_apply i,Fin.insertNth_apply_succAbove]
      rw [he]
      change 0<∏ _ : Fin h, gridPartition 4 1 (1/4)
      have hunit := unit_grid_chart (u := 1/4) (by constructor <;> norm_num)
      have hgw : gridWindow (4*(1/4)-1)=1 := by
        rw [gridWindow,Real.smoothTransition.one_of_one_le (by norm_num),Real.smoothTransition.zero_of_nonpos (by norm_num)]; norm_num
      simp only [hunit,hgw,Finset.prod_const_one,zero_lt_one]
    change lastAngularWindow u*angularOrbit (angularCutoff h) (sphereAngles u)≠0
    have hw : lastAngularWindow u=1 := by simp [u,v,lastAngularWindow,EuclideanSpace.single]
    simpa only [hw,one_mul] using hp.ne'

end ShallowSobolev
