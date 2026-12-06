module

public import ShallowSobolev.ChartCutoff

/-! # Response of the critical target before removing occupied cells

The sign from differentiating the ridge is included in the carrier. Each
separated frequency then contributes exactly the same strictly positive
constant after multiplication by its offset Sobolev weight.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

def chartCarrier (h k q : ℕ) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  (-1:ℝ)^(k+1)*(angularCutoff h (angularPart x)*(fourier (q:ℤ) (x (Fin.last h))).re)

private theorem chartCarrier_signed (h k q : ℕ) (hp : q%2=(k+1)%2) (u : UnitNormal h) (b : ℝ) :
    signedOrbitAverage (k+1) (chartCarrier h k q) (nodeAngles u.val b)=
      (-1:ℝ)^(k+1)*angularOrbit (angularCutoff h) (sphereAngles u)*Real.cos (q*Real.arccos b) := by
  rw [nodeAngles_eq_chart]
  have hC {d : ℕ} (p : ℕ) (A : ℝ) (F : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
      signedOrbitAverage p (fun y ↦ A*F y) x=A*signedOrbitAverage p F x := by
    simp only [signedOrbitAverage,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl; intro g _; ring
  unfold chartCarrier
  rw [hC,signed_angular_carrier _ _ hp]
  have hh : (fourier (q:ℤ) (unitAngle b)).re=Real.cos (q*Real.arccos b) := by
    rw [unitAngle,fourier_coe_apply]
    have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    rw [show 2*(Real.pi:ℂ)*Complex.I*((q:ℤ):ℂ)*((Real.arccos b/(2*Real.pi):ℝ):ℂ)/↑(1:ℝ) =
      (((q:ℝ)*Real.arccos b:ℝ):ℂ)*Complex.I by push_cast; field_simp,Complex.exp_ofReal_mul_I_re]
  rw [hh]; ring

theorem chartCarrier_response (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) (c : ℝ) {j : ℕ} (hj : j∈I)
    (hp : q j%2=(k+1)%2) (hq : 2*criticalWindow (h+1) k+1<q j)
    (hsep : ∀ i ∈ I, i≠j → q i+4*criticalWindow (h+1) k+2<q j ∨ q j+4*criticalWindow (h+1) k+2<q i) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    targetTorusResponse k L I q c (chartCarrier h k (q j)) =
      c*chartMass h*(Real.sqrt I.card)⁻¹*((q j:ℝ)^β)⁻¹*(windowMass (2*L)/2) := by
  let L := criticalWindow (h+1) k
  let W (u : UnitNormal h) := lastAngularWindow u*angularOrbit (angularCutoff h) (sphereAngles u)
  let E (b : ℝ) := criticalDensity h k I q b * positivePower (L+1/2) (1-b^2)*Real.cos ((q j:ℝ)*Real.arccos b)
  have he (t : criticalParameters h) : (c*(k.factorial:ℝ)⁻¹*criticalDensity h k I q t.2)*
      (coneRidgeWindow k L t.1 t.2*signedOrbitAverage (k+1) (chartCarrier h k (q j)) (nodeAngles t.1.val t.2)) =
      c*(W t.1*E t.2) := by
    rw [chartCarrier_signed _ _ _ hp]
    have hc : ((-1:ℝ)^(k+1))^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    calc
      _ = c*(W t.1*E t.2)*((k.factorial:ℝ)⁻¹*k.factorial)*((-1:ℝ)^(k+1))^2 := by
        dsimp only [coneRidgeWindow,W,E]; ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity),hc]; ring
  have hraw : targetTorusResponse k L I q c (chartCarrier h k (q j)) =
      ∫ t : criticalParameters h, c*(W t.1*E t.2) ∂criticalParameterMeasure h := integral_congr_ae (.of_forall he)
  change targetTorusResponse k L I q c (chartCarrier h k (q j))=_
  rw [hraw,integral_const_mul,criticalParameterMeasure,integral_prod_mul,
    ← intervalIntegral.integral_of_le (show (-1:ℝ)≤1 by norm_num)]
  have hd := critical_density_diagonal h k I q hj hq hsep
  change (∫ b in (-1:ℝ)..1, E b)=_ at hd
  rw [hd]
  change c*(chartMass h*_)=_
  ring

/-- The sum of the uncorrected responses, including the sign and all
normalization factors. The constant is independent of the number of bands. -/
theorem uncorrected_chart_response (h k : ℕ) (I : Finset ℕ) (q : ℕ → ℕ) {c : ℝ} (hc : 0<c)
    (hI : I.Nonempty) (hp : ∀ j ∈ I, q j%2=(k+1)%2)
    (hq : ∀ j ∈ I, 2*criticalWindow (h+1) k+1<q j)
    (hsep : ∀ j ∈ I, ∀ i ∈ I, i≠j → q i+4*criticalWindow (h+1) k+2<q j ∨ q j+4*criticalWindow (h+1) k+2<q i) :
    let L := criticalWindow (h+1) k
    let β := (h:ℝ)*((k+1:ℕ)-1/2)
    let A := c*chartMass h*(windowMass (2*L)/2)
    0<A ∧ (∑ j ∈ I, (q j:ℝ)^β*targetTorusResponse k L I q c (chartCarrier h k (q j)))=A*Real.sqrt I.card := by
  let L := criticalWindow (h+1) k
  let β := (h:ℝ)*((k+1:ℕ)-1/2)
  let A := c*chartMass h*(windowMass (2*L)/2)
  have hJ : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
  refine ⟨mul_pos (mul_pos hc (chartMass_pos _)) (div_pos (windowMass_pos _) (by norm_num)),?_⟩
  have he (j : ℕ) (hj : j∈I) : (q j:ℝ)^β*targetTorusResponse k L I q c (chartCarrier h k (q j))=A*(Real.sqrt I.card)⁻¹ := by
    rw [chartCarrier_response _ _ _ _ _ hj (hp j hj) (hq j hj) (hsep j hj)]
    have hq' : 0<(q j:ℝ) := by exact_mod_cast (by have := hq j hj; omega : 0<q j)
    have hx : (q j:ℝ)^β≠0 := (Real.rpow_pos_of_pos hq' _).ne'
    dsimp only [A]
    change (q j:ℝ)^β*(c*chartMass h*(Real.sqrt I.card)⁻¹*((q j:ℝ)^β)⁻¹*(windowMass (2*L)/2))=_
    field_simp
  change (∑ j ∈ I, (q j:ℝ)^β*targetTorusResponse k L I q c (chartCarrier h k (q j)))=_
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  change (I.card:ℝ)*(A*(Real.sqrt I.card)⁻¹)=A*Real.sqrt I.card
  calc
    _ = A*((Real.sqrt I.card)^2*(Real.sqrt I.card)⁻¹) := by rw [Real.sq_sqrt hJ.le]; ring
    _ = _ := by field_simp [(Real.sqrt_pos.mpr hJ).ne']

end ShallowSobolev
