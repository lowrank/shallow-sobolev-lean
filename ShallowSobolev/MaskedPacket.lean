module

public import ShallowSobolev.RankResponse
public import ShallowSobolev.PacketLeakage

/-! # Fourier expansion after imposing the heavy-cell masks

Each grid mask is a finite polynomial of controlled degree and cardinality.
Multiplying by the tilted mask therefore gives an exact finite sum of the
cell packets. All coefficients and their index sets may depend on the nodes.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus FourierTransform
open scoped Real InnerProductSpace SchwartzMap

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

def complexWindow {X : Type*} [TopologicalSpace X] (f : C(X,ℝ)) : C(X,ℂ) :=
  ⟨fun x ↦ (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩

def cutoffSchwartz (h : ℕ) : 𝓢(Space h,ℂ) :=
  ((chartCutoff_compact h).comp_left (g := Complex.ofReal) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (chartCutoff_smooth h))

theorem cutoffSchwartz_support (h : ℕ) : tsupport (cutoffSchwartz h) ⊆ physicalCube h 1 :=
  (tsupport_comp_subset (g := Complex.ofReal) rfl _).trans (chartCutoff_cube h)

theorem cutoffSchwartz_decay (h u : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ ξ : Space h,
    (1+‖ξ‖)^u*‖𝓕 (cutoffSchwartz h) ξ‖≤C := by
  let f := cutoffSchwartz h
  have hc : HasCompactSupport (f : Space h → ℂ) := (chartCutoff_compact h).comp_left (g := Complex.ofReal) rfl
  obtain ⟨A,hA,HA⟩ := hc.exists_bound_iteratedFDeriv (f.smooth ⊤) u
  refine ⟨Real.sqrt ((2:ℝ)^u*(1+(h:ℝ))^u)*A,by positivity,fun ξ ↦ ?_⟩
  simpa only [div_one] using chart_jet_fourier_decay (K := 1) le_rfl hA u f (cutoffSchwartz_support h)
    (fun b hb x ↦ by simpa only [one_pow,mul_one] using HA b hb x) ξ

def cellAngular {h K : ℕ} (i : Fin h → ZMod K) : C(UnitAddTorus (Fin h),ℂ) :=
  complexWindow ((angularCutoff h)*⟨fun θ ↦ ∏ t, circleGrid K (i t) (θ t),
    continuous_finsetProd _ (fun t _ ↦ (circleGrid K (i t)).continuous.comp (continuous_apply t))⟩)

theorem cellAngular_chart {h K : ℕ} (i : Fin h → ZMod K) (θ : UnitAddTorus (Fin h)) :
    cellAngular i θ=chartCellSchwartz i (fromTorus 1 θ) := by
  have he (t : Fin h) : circleGrid K (i t) (θ t)=gridPartition K (i t) ((fromTorus 1 θ) t) := by
    let u := centeredPosition (θ t)
    have hu : (u:UnitAddCircle)=θ t := AddCircle.coe_equivIoc
    change circleGrid K (i t) (θ t)=gridPartition K (i t) (1*u)
    rw [one_mul,← hu]; rfl
  change (((angularCutoff h θ)*(∏ t, circleGrid K (i t) (θ t)):ℝ):ℂ)=_
  simp only [he,angularCutoff_chart]; rfl

theorem cellAngular_zero {h K : ℕ} (i : Fin h → ZMod K) (θ : UnitAddTorus (Fin h)) (hθ : angularCutoff h θ=0) :
    cellAngular i θ=0 := by
  change ((angularCutoff h θ * _:ℝ):ℂ)=0
  rw [hθ,zero_mul,Complex.ofReal_zero]

def maskedPacket {h : ℕ} (A : C(UnitAddTorus (Fin h),ℂ)) (B : C(UnitAddCircle,ℂ))
    (P : C(UnitAddTorus (Fin (h+1)),ℂ)) (q : ℤ) (ζ : Space h) : C(UnitAddTorus (Fin (h+1)),ℂ) :=
  ⟨fun x ↦ A (angularPart x)*fourier q (x (Fin.last h))*P (chartShear ζ x)*B ((chartShear ζ x) (Fin.last h)),
    by
      have hθ : Continuous (angularPart (h := h)) := continuous_pi fun i ↦ continuous_apply i.castSucc
      have ht : Continuous (fun x : UnitAddTorus (Fin (h+1)) ↦ x (Fin.last h)) := continuous_apply _
      exact (((A.continuous.comp hθ).mul ((fourier q).continuous.comp ht)).mul (P.continuous.comp (chartShear_continuous ζ))).mul
        (B.continuous.comp (ht.comp (chartShear_continuous ζ)))⟩

theorem maskedPacket_mode {h : ℕ} (A : C(UnitAddTorus (Fin h),ℂ)) (f : 𝓢(Space h,ℂ))
    (hf : ∀ θ, A θ=f (fromTorus 1 θ)) (hz : ∀ θ, angularCutoff h θ=0 → A θ=0)
    (B : C(UnitAddCircle,ℂ)) (w : Fin (h+1) → ℤ) (q : ℤ) (ζ : Space h) :
    ⇑(maskedPacket A B (mFourier w) q ζ)=cellPacket f B (fun i ↦ w i.castSucc) q (w (Fin.last h)) ζ := by
  funext x; let θ := angularPart x
  change A θ*fourier q _*mFourier w (chartShear ζ x)*B _=_
  by_cases hθ : angularCutoff h θ=0
  · rw [hz θ hθ,zero_mul,zero_mul,zero_mul]
    have hx := (hf θ).symm.trans (hz θ hθ)
    simp only [cellPacket,← show θ=angularPart x from rfl,hx,mul_zero,zero_mul]
  · have hsh : chartShear ζ x=angleOffset θ (x (Fin.last h)+((⟪ζ,fromTorus 1 θ⟫_ℝ:ℝ):UnitAddCircle)) := by
      rw [chartShear_agrees ζ x hθ]; unfold tiltedPoint tiltOffset
      simp only [θ,AddCircle.coe_add,show (centeredPosition (x (Fin.last h)):UnitAddCircle)=x (Fin.last h) from AddCircle.coe_equivIoc]
    rw [hsh,mFourier_angleOffset,hf]
    simp only [cellPacket,θ,angleOffset,Fin.insertNth_apply_same]; ring

theorem torus_coefficient_sum {h : ℕ} {ι : Type*} (S : Finset ι) (f : ι → C(UnitAddTorus (Fin h),ℂ))
    (c : ι → ℂ) (v : Fin h → ℤ) :
    mFourierCoeff (⇑(∑ i ∈ S, c i • f i)) v=∑ i ∈ S, c i*mFourierCoeff (f i) v := by
  unfold mFourierCoeff
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl; intro i _
    simp only [mul_left_comm (mFourier (-v) _) (c i),integral_const_mul]
  · intro i _; exact ((mFourier (-v)).continuous.mul (continuous_const.mul (f i).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem maskedPacket_expansion {h : ℕ} (A : C(UnitAddTorus (Fin h),ℂ)) (f : 𝓢(Space h,ℂ))
    (hf : ∀ θ, A θ=f (fromTorus 1 θ)) (hz : ∀ θ, angularCutoff h θ=0 → A θ=0)
    (B : C(UnitAddCircle,ℂ)) (S : Finset (Fin (h+1) → ℤ)) (a : (Fin (h+1) → ℤ) → ℂ)
    (q : ℤ) (ζ : Space h) (v : Fin (h+1) → ℤ) :
    mFourierCoeff (maskedPacket A B (torusPolynomial S a) q ζ) v=
      ∑ w ∈ S, a w*mFourierCoeff (cellPacket f B (fun i ↦ w i.castSucc) q (w (Fin.last h)) ζ) v := by
  have he : maskedPacket A B (torusPolynomial S a) q ζ=∑ w ∈ S, a w • maskedPacket A B (mFourier w) q ζ := by
    ext x; simp only [maskedPacket,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      torusPolynomial_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl; intro w _; ring
  rw [he,torus_coefficient_sum]; simp only [maskedPacket_mode A f hf hz]

def maskWindow {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q)))
    (q R : ℕ) (z : ZMod Q) : C(UnitAddTorus (Fin (h+1)),ℂ) :=
  complexWindow ⟨gridMask (q/boxDenominator (h+1) R) R H z,
    (nodePolynomial_continuous (gridBoxFrequency (h+1) (q/boxDenominator (h+1) R)) (groupCenters H z)).pow R⟩

/-- Every carrier uses at most `(2q+1)^d` polynomial modes in each
mask. The sum of their angular and offset degrees is at most `q/50`. -/
theorem maskWindow_spectrum {h K D Q : ℕ} [NeZero K] [NeZero D] [NeZero Q] (H : Finset (GridCell h K (D*Q)))
    (q R : ℕ) (hq : 0<q) (hD : 4*q≤D) (z : ZMod Q) :
    ∃ (S : Finset (Fin (h+1) → ℤ)) (a : (Fin (h+1) → ℤ) → ℂ),
      maskWindow H q R z=torusPolynomial S a ∧ S.card≤(2*q+1)^(h+1) ∧
      ∀ w ∈ S, 50*modeMass w≤(q:ℝ) ∧ ‖a w‖≤1 := by
  let m := q/boxDenominator (h+1) R
  have hf := box_resolution (h := h) (R := R) hq hD
  obtain ⟨S,a,he,hs,hc,ha⟩ := node_power_spectrum (gridBoxFrequency (h+1) m) (groupCenters H z)
    (by positivity) (gridBoxFrequency_width (h+1) m) R
  have hb : 50*(R*((h+1)*m))≤q := hf.2.2
  refine ⟨S,a,?_,hc.trans (Nat.pow_le_pow_left (by omega) _),?_⟩
  · ext x
    change ((nodePolynomial _ _ x^R:ℝ):ℂ)=_
    rw [he x,Complex.ofReal_pow]
  · intro w hw
    refine ⟨?_,ha w hw⟩
    have H' := (Nat.mul_le_mul_left 50 (hs w hw)).trans hf.2.2
    have he' (i : Fin (h+1)) : ((w i).natAbs:ℝ)=|(w i:ℝ)| := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
    have hd := Nat.cast_le (α := ℝ).mpr H'
    push_cast at hd; simpa only [modeMass,he'] using hd

end ShallowSobolev
