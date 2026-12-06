module

public import ShallowSobolev.ConeBandNorm
public import ShallowSobolev.ReflectedNodes

/-! # Modulating the offset carrier by a finite Fourier polynomial

The product of a carrier with each reflected character splits into two
Chebyshev modes. Both have supported spatial inverses when the carrier
frequency exceeds the degree of the entire box.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Finset UnitAddTorus
open scoped ENNReal Real InnerProductSpace

namespace ShallowSobolev

private theorem offset_regular {p : ℕ} {σ : ℝ} (hσ : (p:ℝ) < σ) (P : ℝ[X]) :
    ContDiff ℝ p (weightedOffset σ P) :=
  ((contDiff_positivePower p hσ).comp (contDiff_const.sub (contDiff_id.pow 2))).mul
    (by exact_mod_cast P.contDiff_aeval p)

private def offsetDerivative (p : ℕ) (σ : ℝ) (P : ℝ[X]) (b : ℝ) : ℝ :=
  iteratedDeriv p (weightedOffset σ P) b

private theorem offsetDerivative_add {p : ℕ} {σ : ℝ} (hσ : (p:ℝ) < σ) (P Q : ℝ[X]) (b : ℝ) :
    offsetDerivative p σ (P+Q) b = offsetDerivative p σ P b + offsetDerivative p σ Q b := by
  have he : weightedOffset σ (P+Q) = weightedOffset σ P + weightedOffset σ Q := by
    funext x; simp [weightedOffset,mul_add]
  rw [offsetDerivative, he, iteratedDeriv_add (offset_regular hσ P).contDiffAt (offset_regular hσ Q).contDiffAt]
  rfl

private theorem offsetDerivative_smul (p : ℕ) (σ c : ℝ) (P : ℝ[X]) (b : ℝ) :
    offsetDerivative p σ (c • P) b = c * offsetDerivative p σ P b := by
  have he : weightedOffset σ (c • P) = (fun x ↦ c * weightedOffset σ P x) := by
    funext x; simp [weightedOffset, Polynomial.eval_smul, mul_left_comm]
  rw [offsetDerivative, he, iteratedDeriv_const_mul_field]
  rfl

private def supportedOffsets (h p : ℕ) (σ : ℝ) (hσ : (p:ℝ) < σ) :
    Submodule ℝ (UnitNormal h → ℝ[X]) where
  carrier := {P | SupportedProfile (fun u b ↦ (lastAngularWindow u : ℂ) * (offsetDerivative p σ (P u) b : ℂ))}
  zero_mem' := by
    have he (b : ℝ) : offsetDerivative p σ 0 b = 0 := by
      simpa using offsetDerivative_smul p σ 0 0 b
    exact ⟨0, continuous_zero, HasCompactSupport.zero, by simp, by simp [radonProfile, he]⟩
  add_mem' := by
    intro P Q hP hQ
    simpa only [Set.mem_ofPred_eq, Pi.add_apply, offsetDerivative_add hσ, Complex.ofReal_add, mul_add] using hP.add hQ
  smul_mem' := by
    intro c P hP
    simpa only [Set.mem_ofPred_eq, Pi.smul_apply, offsetDerivative_smul, Complex.ofReal_mul, mul_left_comm] using hP.scale (c : ℂ)

def angularCosines {h : ℕ} (a : Fin h → ℕ) (u : UnitNormal h) :=
  ∏ i, (Chebyshev.T ℝ (a i : ℤ)).eval (u.val i.castSucc)

private theorem supported_angular_mode {h p L m : ℕ} (a : Fin h → ℕ)
    (hw : (h:ℝ)/2+p < L+1/2) (hc : (2+∑ i, a i)+2*L+2 ≤ m)
    (hp : (2+∑ i, a i)%2 = (m+p)%2) {hσ : (p:ℝ) < L+1/2} :
    (fun u ↦ angularCosines a u • Chebyshev.T ℝ (m:ℤ)) ∈ supportedOffsets h p (L+1/2) hσ := by
  have H := angularSpace_supported hw hc hp (angularCarrier_mem a)
  change SupportedProfile (fun u b ↦ (lastAngularWindow u:ℂ) * (offsetDerivative p _ (angularCosines a u • Chebyshev.T ℝ (m:ℤ)) b:ℂ))
  simp only [offsetDerivative_smul]
  simpa only [offsetDerivative, iteratedDeriv_eq_iterate, ← offsetCarrier_eq_weightedOffset,
    Complex.ofReal_mul, angularCarrier, angularCosines, lastAngularWindow, mul_assoc] using H

private def modePolynomial {h : ℕ} (q : ℕ) (n : Fin (h+1) → ℤ) (u : UnitNormal h) : ℝ[X] :=
  angularCosines (fun i ↦ (n i.castSucc).natAbs) u •
    (Chebyshev.T ℝ (q:ℤ) * Chebyshev.T ℝ ((n (Fin.last h)).natAbs:ℤ))

private theorem modePolynomial_supported {h p L q : ℕ} (n : Fin (h+1) → ℤ)
    (hw : (h:ℝ)/2+p < L+1/2) (hc : 2 + (∑ i, (n i).natAbs) + 2*L+2 ≤ q)
    (he : (∑ i, (n i).natAbs)%2 = 0) (hp : (q+p)%2=0) {hσ : (p:ℝ) < L+1/2} :
    modePolynomial q n ∈ supportedOffsets h p (L+1/2) hσ := by
  let a (i : Fin h) := (n i.castSucc).natAbs
  let j := (n (Fin.last h)).natAbs
  have hn : (∑ i, (n i).natAbs) = (∑ i, a i) + j := Fin.sum_univ_castSucc _
  rw [hn] at hc he
  have hj : j ≤ q := by omega
  let M := supportedOffsets h p (L+1/2) hσ
  have hplus := supported_angular_mode (p := p) (m := q+j) (hσ := hσ) a hw (by omega) (by omega)
  have hminus := supported_angular_mode (p := p) (m := q-j) (hσ := hσ) a hw (by omega) (by omega)
  have T := Chebyshev.T_mul_T ℝ (q:ℤ) (j:ℤ)
  have heq : modePolynomial q n = (1/2:ℝ) •
      ((fun u ↦ angularCosines a u • Chebyshev.T ℝ ((q+j:ℕ):ℤ)) +
       (fun u ↦ angularCosines a u • Chebyshev.T ℝ ((q-j:ℕ):ℤ))) := by
    funext u
    simp only [Pi.smul_apply,Pi.add_apply,Nat.cast_add,Nat.cast_sub hj]
    rw [← smul_add, ← T]
    change angularCosines a u • (Chebyshev.T ℝ (q:ℤ) * Chebyshev.T ℝ (j:ℤ)) = _
    rw [mul_assoc, two_mul, smul_add, ← add_smul, smul_smul]
    congr 1; ring
  rw [heq]
  exact M.smul_mem _ (M.add_mem hplus hminus)

private theorem modePolynomial_degree {h : ℕ} (q : ℕ) (n : Fin (h+1) → ℤ) (u : UnitNormal h) :
    (modePolynomial q n u).natDegree ≤ q + (n (Fin.last h)).natAbs :=
  (natDegree_smul_le _ _).trans ((natDegree_mul_le ..).trans_eq (by simp only [Chebyshev.natDegree_T,Int.natAbs_natCast]))

private theorem fourier_angle_real (n : ℤ) (t : ℝ) :
    (fourier n ((t/(2*Real.pi):ℝ):UnitAddCircle)).re = (Chebyshev.T ℝ (n.natAbs:ℤ)).eval (Real.cos t) := by
  rw [fourier_coe_apply, Chebyshev.T_real_cos]
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(((t/(2*Real.pi):ℝ):ℂ))/↑(1:ℝ) = (((n:ℝ)*t:ℝ):ℂ)*Complex.I := by
    push_cast; field_simp
  rw [he, Complex.exp_ofReal_mul_I_re]
  cases n with
  | ofNat j => simp
  | negSucc j => simp only [Int.cast_negSucc, Int.natAbs_negSucc, Int.cast_natCast, neg_mul, Real.cos_neg]

private theorem modePolynomial_chart {h : ℕ} (q : ℕ) (n : Fin (h+1) → ℤ) (u : UnitNormal h) (t : ℝ) :
    (modePolynomial q n u).eval (Real.cos t) =
      (fourier (q:ℤ) ((t/(2*Real.pi):ℝ):UnitAddCircle)).re *
        ∏ i, (fourier (n i) ((angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle)) i)).re := by
  have he (i : Fin h) : |u.val i.castSucc| ≤ 1 := by
    simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.property] using PiLp.norm_apply_le u.val i.castSucc
  rw [Fin.prod_univ_castSucc]
  simp only [angleOffset, Fin.insertNth_apply_same, ← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove,
    sphereAngles, fourier_angle_real, Int.natAbs_natCast,
    modePolynomial, Polynomial.eval_smul, Polynomial.eval_mul, smul_eq_mul, angularCosines]
  simp only [Fin.succAbove_last_apply, fourier_unitAngle_real _ _ (he _)]
  ring

private def evenCoefficient {d : ℕ} (n : Fin d → ℤ) (c : ℂ) : ℝ :=
  if (∑ i, (n i).natAbs)%2 = 0 then c.re else 0

private theorem orbitAverage_expansion {d : ℕ} {ι : Type*} [Fintype ι]
    (n : ι → Fin d → ℤ) (c : ι → ℂ) (V : UnitAddTorus (Fin d) → ℝ)
    (hV : ∀ x, (V x : ℂ) = ∑ j, c j * mFourier (n j) x) (x : UnitAddTorus (Fin d)) :
    orbitAverage V x = ∑ j, evenCoefficient (n j) (c j) * ∏ i, (fourier (n j i) (x i)).re := by
  classical
  have hh : ((orbitAverage V x:ℝ):ℂ) = ∑ j, c j * orbitAverage (mFourier (n j)) x := by
    unfold orbitAverage
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, hV, Complex.real_smul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    ring
  have ht (j : ι) : (c j * orbitAverage (mFourier (n j)) x).re =
      evenCoefficient (n j) (c j) * ∏ i, (fourier (n j i) (x i)).re := by
    rw [orbitAverage_mFourier]
    by_cases h : (∑ i, (n j i).natAbs)%2 = 0
    · simp only [evenCoefficient,h,ite_true, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    · simp [evenCoefficient,h]
  simpa only [Complex.ofReal_re, Complex.re_sum, ht] using congrArg Complex.re hh

/-- Multiplication by a carrier after reflection averaging on the torus. -/
def modulatedCarrier {h : ℕ} (q : ℕ) (V : UnitAddTorus (Fin (h+1)) → ℝ) (x : UnitAddTorus (Fin (h+1))) : ℝ :=
  (fourier (q:ℤ) (x (Fin.last h))).re * orbitAverage V x

theorem modulatedCarrier_continuous {h : ℕ} (q : ℕ) {V : UnitAddTorus (Fin (h+1)) → ℝ} (hV : Continuous V) :
    Continuous (modulatedCarrier q V) := by
  unfold modulatedCarrier
  apply Continuous.mul _ (orbitAverage_continuous hV)
  exact Complex.continuous_re.comp ((fourier (q:ℤ)).continuous.comp (continuous_apply (Fin.last h)))

theorem modulatedCarrier_energy {h : ℕ} (q : ℕ) {V : UnitAddTorus (Fin (h+1)) → ℝ} (hV : Continuous V) :
    (∫ x, (modulatedCarrier q V x)^2 ∂torusMeasure (h+1)) ≤ ∫ x, (V x)^2 ∂torusMeasure (h+1) := by
  let : IsProbabilityMeasure (torusMeasure (h+1)) := by unfold torusMeasure; infer_instance
  apply le_trans _ (orbitAverage_energy hV)
  apply integral_mono (((modulatedCarrier_continuous q hV).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((orbitAverage_continuous hV).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  change ((fourier (q:ℤ) (x (Fin.last h))).re * orbitAverage V x)^2 ≤ (orbitAverage V x)^2
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  have hn : |(fourier (q:ℤ) (x (Fin.last h))).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (by simp [fourier_apply])
  nlinarith [sq_abs (fourier (q:ℤ) (x (Fin.last h))).re, abs_nonneg (fourier (q:ℤ) (x (Fin.last h))).re]

/-- The full modulated polynomial admits one supported inverse. Its degree is
at most twice the carrier, regardless of the number of Fourier coefficients. -/
theorem modulated_polynomial {h p L q : ℕ} {ι : Type*} [Fintype ι]
    (n : ι → Fin (h+1) → ℤ) (c : ι → ℂ) (V : UnitAddTorus (Fin (h+1)) → ℝ)
    (hV : ∀ x, (V x : ℂ) = ∑ j, c j * mFourier (n j) x) (hw : (h:ℝ)/2+p < L+1/2)
    (hc : ∀ j, 2 + (∑ i, (n j i).natAbs) + 2*L+2 ≤ q) (hp : (q+p)%2=0) :
    ∃ P : UnitNormal h → ℝ[X], (∀ u, (P u).natDegree ≤ 2*q) ∧
      (∀ u t, (P u).eval (Real.cos t) = modulatedCarrier q V (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle))) ∧
      SupportedProfile (fun u b ↦ ((lastAngularWindow u * (deriv^[p]) (weightedOffset (L+1/2) (P u)) b : ℝ):ℂ)) := by
  classical
  let e (j : ι) := evenCoefficient (n j) (c j)
  let P := ∑ j, e j • modePolynomial q (n j)
  have hσ : (p:ℝ) < L+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  let M := supportedOffsets h p (L+1/2) hσ
  have hP : P ∈ M := by
    apply M.sum_mem
    intro j _
    by_cases he : (∑ i, (n j i).natAbs)%2=0
    · exact M.smul_mem _ (modePolynomial_supported _ hw (hc j) he hp)
    · simp [e,evenCoefficient,he]
  refine ⟨P, fun u ↦ ?_, fun u t ↦ ?_, ?_⟩
  · simp only [P, Finset.sum_apply, Pi.smul_apply]
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hj := hc j
    have hh := single_le_sum (s := (univ : Finset (Fin (h+1)))) (f := fun i ↦ (n j i).natAbs)
      (fun i _ ↦ Nat.zero_le _) (mem_univ (Fin.last h))
    exact (natDegree_smul_le ..).trans ((modePolynomial_degree ..).trans (by omega))
  · simp only [P, Finset.sum_apply, Pi.smul_apply, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, modePolynomial_chart,
      modulatedCarrier, orbitAverage_expansion n c V hV, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [angleOffset, Fin.insertNth_apply_same,e]
    ring
  · change SupportedProfile (fun u b ↦ (lastAngularWindow u:ℂ) * (offsetDerivative p _ (P u) b:ℂ)) at hP
    simpa only [offsetDerivative, iteratedDeriv_eq_iterate, Complex.ofReal_mul] using hP

/-- The real part of a Fourier polynomial on the full parameter torus. -/
def torusPolynomial {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d),ℂ) := ∑ n ∈ S, c n • mFourier n

theorem torusPolynomial_apply {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) : torusPolynomial S c x=∑ n ∈ S, c n*mFourier n x := by
  simp [torusPolynomial,ContinuousMap.sum_apply,smul_eq_mul]

def signedTorusPolynomial {d : ℕ} (p : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d),ℝ) :=
  ⟨signedOrbitAverage p (fun x ↦ (torusPolynomial S c x).re),
    signedOrbitAverage_continuous (Complex.continuous_re.comp (torusPolynomial S c).continuous)⟩

/-- Cone condition for the compact angular inverse, including its offset window. -/
def inTestCone {h : ℕ} (L : ℕ) (n : Fin (h+1) → ℤ) : Prop :=
  (2+∑ i : Fin h, (n i.castSucc).natAbs)+2*L+2 ≤ (n (Fin.last h)).natAbs

def signedCoefficient {d : ℕ} (p : ℕ) (n : Fin d → ℤ) (c : ℂ) : ℝ :=
  if (∑ i, (n i).natAbs)%2=p%2 then c.re else 0

def coneOffsetPolynomial {h : ℕ} (p : ℕ) (S : Finset (Fin (h+1) → ℤ)) (c : (Fin (h+1) → ℤ) → ℂ)
    (u : UnitNormal h) : ℝ[X] :=
  ∑ n ∈ S, (signedCoefficient p n (c n) * angularCosines (fun i ↦ (n i.castSucc).natAbs) u) •
    Chebyshev.T ℝ ((n (Fin.last h)).natAbs:ℤ)

theorem coneOffsetPolynomial_degree {h p Q : ℕ} (hQ : 0<Q) (S : Finset (Fin (h+1) → ℤ))
    (c : (Fin (h+1) → ℤ) → ℂ) (hm : ∀ n ∈ S, (n (Fin.last h)).natAbs<Q) (u : UnitNormal h) :
    (coneOffsetPolynomial p S c u).natDegree<Q := by
  have h : (coneOffsetPolynomial p S c u).natDegree ≤ Q-1 := by
    unfold coneOffsetPolynomial
    apply natDegree_sum_le_of_forall_le
    intro n hn; apply (natDegree_smul_le ..).trans
    rw [Chebyshev.natDegree_T,Int.natAbs_natCast]
    have := hm n hn; omega
  omega

theorem coneOffsetPolynomial_chart {h p : ℕ} (S : Finset (Fin (h+1) → ℤ))
    (c : (Fin (h+1) → ℤ) → ℂ) (u : UnitNormal h) (t : ℝ) :
    (coneOffsetPolynomial p S c u).eval (Real.cos t) =
      signedTorusPolynomial p S c (angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle)) := by
  let z := angleOffset (sphereAngles u) ((t/(2*Real.pi):ℝ):UnitAddCircle)
  change _=signedOrbitAverage p (fun x ↦ (torusPolynomial S c x).re) z
  simp only [torusPolynomial_apply,signedOrbitAverage_expansion,coneOffsetPolynomial,eval_finsetSum,eval_smul,smul_eq_mul]
  apply sum_congr rfl; intro n _
  have he := modePolynomial_chart (h := h) 0 n u t
  simp only [modePolynomial,Chebyshev.T_zero,one_mul,eval_smul,smul_eq_mul,Nat.cast_zero,
    fourier_zero,Complex.one_re] at he
  dsimp only [signedCoefficient,z]
  rw [← he]; ring

private theorem coneOffsetPolynomial_mem {h p L : ℕ} (hw : (h:ℝ)/2+p < L+1/2) {hσ : (p:ℝ) < L+1/2}
    (S : Finset (Fin (h+1) → ℤ)) (c : (Fin (h+1) → ℤ) → ℂ) (hc : ∀ n ∈ S, inTestCone L n) :
    coneOffsetPolynomial p S c ∈ supportedOffsets h p (L+1/2) hσ := by
  let M := supportedOffsets h p (L+1/2) hσ
  have he : coneOffsetPolynomial p S c = ∑ n ∈ S, signedCoefficient p n (c n) •
      (fun u ↦ angularCosines (fun i : Fin h ↦ (n i.castSucc).natAbs) u • Chebyshev.T ℝ ((n (Fin.last h)).natAbs:ℤ)) := by
    funext u; simp only [coneOffsetPolynomial,Finset.sum_apply,Pi.smul_apply,smul_smul]
  rw [he]; apply M.sum_mem
  intro n hn
  by_cases hp : (∑ i, (n i).natAbs)%2=p%2
  · apply M.smul_mem
    apply supported_angular_mode _ hw (hc n hn)
    rw [Fin.sum_univ_castSucc] at hp; omega
  · simp [signedCoefficient,hp]

/-- A finite sum of signed cone bands has a single compactly supported real
Radon inverse. The polynomial is specified at every direction and offset. -/
theorem finite_cone_profile {h p L : ℕ} (hw : (h:ℝ)/2+p < L+1/2) (I : Finset ℕ)
    (S : ℕ → Finset (Fin (h+1) → ℤ)) (c : ℕ → (Fin (h+1) → ℤ) → ℂ)
    (hc : ∀ i ∈ I, ∀ n ∈ S i, inTestCone L n) :
    SupportedProfile (fun u b ↦ ((lastAngularWindow u*(deriv^[p]) (weightedOffset (L+1/2)
      (∑ i ∈ I, coneOffsetPolynomial p (S i) (c i) u)) b : ℝ):ℂ)) := by
  have hσ : (p:ℝ)<L+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  let M := supportedOffsets h p (L+1/2) hσ
  have hh := M.sum_mem (t := I) (fun i hi ↦ coneOffsetPolynomial_mem hw (S i) (c i) (hc i hi))
  change SupportedProfile (fun u b ↦ (lastAngularWindow u:ℂ)*
    (offsetDerivative p (L+1/2) ((∑ i ∈ I, coneOffsetPolynomial p (S i) (c i)) u) b:ℂ)) at hh
  simpa only [Finset.sum_apply,offsetDerivative,iteratedDeriv_eq_iterate,Complex.ofReal_mul] using hh

end ShallowSobolev
