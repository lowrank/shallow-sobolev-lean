module

public import ShallowSobolev.ConePairing

/-! # The angular polynomial in a symmetrized Fourier mode

Products of Chebyshev factors in the sphere coordinates have controlled total
degree and parity. The supported inverses of their homogeneous monomials add
to one spatial density with the prescribed data and the exact neuron pairing.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace ShallowSobolev

def angularProduct {h j : ℕ} (v : Fin j → Space (h+1)) (u : UnitNormal h) : ℝ :=
  ∏ i, ⟪(u : Space (h+1)), v i⟫_ℝ

def angularSpace (h D : ℕ) : Submodule ℝ (UnitNormal h → ℝ) :=
  Submodule.span ℝ {F | ∃ j ≤ D, j % 2 = D % 2 ∧ ∃ v : Fin j → Space (h+1), F = angularProduct v}

private theorem angularSpace_mono {h a b : ℕ} (hab : a ≤ b) (hp : a % 2 = b % 2) :
    angularSpace h a ≤ angularSpace h b := by
  apply Submodule.span_mono
  rintro F ⟨j, hj, he, v, rfl⟩
  exact ⟨j, hj.trans hab, he.trans hp, v, rfl⟩

private theorem angular_mul {h a b : ℕ} {F G : UnitNormal h → ℝ}
    (hf : F ∈ angularSpace h a) (hg : G ∈ angularSpace h b) :
    F * G ∈ angularSpace h (a+b) := by
  apply Submodule.span_induction₂ (p := fun f g _ _ ↦ f*g ∈ angularSpace h (a+b))
    _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨j, hj, he, v, rfl⟩ ⟨l, hl, hu, w, rfl⟩
    apply Submodule.subset_span
    refine ⟨j+l, by omega, by omega, Fin.append v w, ?_⟩
    funext u
    simp [angularProduct, Fin.prod_univ_add]
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    exact add_mul x y z ▸ (angularSpace h (a+b)).add_mem hx hy
  · intro x y z _ _ _ hx hy
    exact mul_add x y z ▸ (angularSpace h (a+b)).add_mem hx hy
  · intro c x y _ _ hxy
    rw [smul_mul_assoc]
    exact (angularSpace h (a+b)).smul_mem c hxy
  · intro c x y _ _ hxy
    rw [mul_smul_comm]
    exact (angularSpace h (a+b)).smul_mem c hxy

private theorem angular_one (h : ℕ) : (1 : UnitNormal h → ℝ) ∈ angularSpace h 0 := by
  apply Submodule.subset_span
  exact ⟨0, le_rfl, rfl, Fin.elim0, by ext; simp [angularProduct]⟩

private theorem angular_linear {h : ℕ} (v : Space (h+1)) :
    (fun u : UnitNormal h ↦ ⟪(u : Space (h+1)), v⟫_ℝ) ∈ angularSpace h 1 := by
  apply Submodule.subset_span
  exact ⟨1, le_rfl, rfl, fun _ ↦ v, by ext; simp [angularProduct]⟩

theorem angular_chebyshev {h : ℕ} (v : Space (h+1)) (n : ℕ) :
    (fun u : UnitNormal h ↦ (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval ⟪(u : Space (h+1)), v⟫_ℝ)
      ∈ angularSpace h n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, Pi.one_def] using! angular_one h
  | one => simpa using angular_linear v
  | more n hn hn₁ =>
    let A (u : UnitNormal h) := ⟪(u : Space (h+1)), v⟫_ℝ
    let T (j : ℕ) (u : UnitNormal h) := (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (A u)
    change T (n+2) ∈ _
    have he : T (n+2) = (2 : ℝ) • (A * T (n+1)) - T n := by
      funext u
      simp only [T, Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.T_add_two,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Nat.cast_one]
      ring
    rw [he]
    apply (angularSpace h (n+2)).sub_mem
    · apply (angularSpace h (n+2)).smul_mem
      have hh := angular_mul (angular_linear v) hn₁
      rwa [show 1 + (n+1) = n+2 by omega] at hh
    · exact angularSpace_mono (by omega) (by omega) hn

private theorem angular_prod {h : ℕ} {ι : Type*} (I : Finset ι)
    (D : ι → ℕ) (F : ι → UnitNormal h → ℝ) (hF : ∀ i ∈ I, F i ∈ angularSpace h (D i)) :
    (∏ i ∈ I, F i) ∈ angularSpace h (∑ i ∈ I, D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using angular_one h
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact angular_mul (hF i (Finset.mem_insert_self ..)) (ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

/-- The angular factor of the note, including the square of the last normal coordinate. -/
def angularCarrier {h : ℕ} (a : Fin h → ℕ) (u : UnitNormal h) : ℝ :=
  (u.val (Fin.last h)) ^ 2 * ∏ i, (Polynomial.Chebyshev.T ℝ (a i : ℤ)).eval (u.val i.castSucc)

theorem angularCarrier_mem {h : ℕ} (a : Fin h → ℕ) :
    angularCarrier a ∈ angularSpace h (2 + ∑ i, a i) := by
  let v (j : Fin (h+1)) := EuclideanSpace.single j (1 : ℝ)
  have he (u : UnitNormal h) (j : Fin (h+1)) : ⟪(u : Space (h+1)), v j⟫_ℝ = u.val j := by
    simp [v, EuclideanSpace.inner_single_right]
  have hs := angular_mul (angular_linear (v (Fin.last h))) (angular_linear (v (Fin.last h)))
  have hP := angular_prod (h := h) Finset.univ a (fun i (u : UnitNormal h) ↦ (Polynomial.Chebyshev.T ℝ (a i : ℤ)).eval
    ⟪(u : Space (h+1)), v i.castSucc⟫_ℝ) (fun i _ ↦ angular_chebyshev _ _)
  have ht := angular_mul hs hP
  change (fun u : UnitNormal h ↦ u.val (Fin.last h) ^ 2 *
    ∏ i, (Polynomial.Chebyshev.T ℝ (a i : ℤ)).eval (u.val i.castSucc)) ∈ _
  simpa only [he, Pi.mul_def, Finset.prod_fn, pow_two] using! ht

/-- The range of the Radon transform of continuous, ball-supported densities. -/
def SupportedProfile {h : ℕ} (G : UnitNormal h → ℝ → ℂ) : Prop :=
  ∃ z : Space (h+1) → ℂ, Continuous z ∧ HasCompactSupport z ∧
    (∀ x, 1 < ‖x‖ → z x = 0) ∧ ∀ u b, radonProfile u z b = G u b

theorem integrable_supported_slice {h : ℕ} {f : Space (h+1) → ℂ} (hf : Continuous f)
    (hz : ∀ x, 1 < ‖x‖ → f x = 0) (u : UnitNormal h) (b : ℝ) :
    Integrable (fun y : Fin h → ℝ ↦ f (sliceChart u (b,y))) := by
  apply (hf.comp (continuous_slice u b)).integrable_of_hasCompactSupport
  let K := WithLp.ofLp '' closedBall (0 : Space h) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).image (PiLp.continuous_ofLp ..)
  apply HasCompactSupport.intro' hc hc.isClosed
  intro y hy
  have hn : 1 < ‖WithLp.toLp 2 y‖ :=
    lt_of_not_ge fun hh ↦ hy ⟨WithLp.toLp 2 y, mem_closedBall_zero_iff.mpr hh, rfl⟩
  apply hz
  nlinarith [sq_nonneg b, sliceChart_norm_sq u b y, norm_nonneg (sliceChart u (b,y))]

theorem SupportedProfile.add {h : ℕ} {F G : UnitNormal h → ℝ → ℂ}
    (hf : SupportedProfile F) (hg : SupportedProfile G) :
    SupportedProfile (fun u b ↦ F u b + G u b) := by
  obtain ⟨f, fc, fk, fz, fu⟩ := hf
  obtain ⟨g, gc, gk, gz, gu⟩ := hg
  refine ⟨f+g, fc.add gc, fk.add gk, fun x hx ↦ by simp [fz x hx, gz x hx], fun u b ↦ ?_⟩
  change (∫ y, f (sliceChart u (b,y)) + g (sliceChart u (b,y))) = _
  rw [integral_add (integrable_supported_slice fc fz u b) (integrable_supported_slice gc gz u b)]
  exact congrArg₂ (· + ·) (fu u b) (gu u b)

theorem SupportedProfile.scale {h : ℕ} {F : UnitNormal h → ℝ → ℂ}
    (hf : SupportedProfile F) (c : ℂ) : SupportedProfile (fun u b ↦ c * F u b) := by
  obtain ⟨f, fc, fk, fz, fu⟩ := hf
  refine ⟨fun x ↦ c * f x, continuous_const.mul fc, fk.mul_left, fun x hx ↦ by simp [fz x hx], fun u b ↦ ?_⟩
  change (∫ y, c * f (sliceChart u (b,y))) = _
  rw [integral_const_mul]
  exact congrArg (c * ·) (fu u b)

theorem angularSpace_supported {h L p m D : ℕ}
    (hw : (h : ℝ) / 2 + p < L + 1 / 2) (hcone : D + 2 * L + 2 ≤ m)
    (hpar : D % 2 = (m+p) % 2) {A : UnitNormal h → ℝ} (hA : A ∈ angularSpace h D) :
    SupportedProfile (fun u b ↦ (A u : ℂ) * (((deriv^[p]) (offsetCarrier L m) b : ℝ) : ℂ)) := by
  let g (b : ℝ) : ℂ := (((deriv^[p]) (offsetCarrier L m) b : ℝ) : ℂ)
  change SupportedProfile (fun u b ↦ (A u : ℂ) * g b)
  apply Submodule.span_induction (p := fun a _ ↦ SupportedProfile (fun u b ↦ (a u : ℂ) * g b))
    _ _ _ _ hA
  · rintro _ ⟨j, hj, hpar', v, rfl⟩
    obtain ⟨z, hz, hc, _, ht, hu⟩ :=
      supported_chebyshev_cone_mode h L p m j hw (by omega) (hpar'.trans hpar) v
    exact ⟨z, hz, hc, ht, hu⟩
  · exact ⟨0, continuous_zero, HasCompactSupport.zero, by simp, by simp [radonProfile]⟩
  · intro x y _ _ hx hy
    simpa only [Pi.add_apply, Complex.ofReal_add, add_mul] using hx.add hy
  · intro c x _ hx
    simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] using hx.scale (c : ℂ)

/-- The full reflected angular mode, including the angular window, has one real
neuron test with its exact response at every orientation and offset. -/
theorem angularCarrier_neuron_test {h L k m : ℕ} (hk : 1 ≤ k) (a : Fin h → ℕ)
    (hw : (h : ℝ) / 2 + (k+1 : ℕ) < L + 1 / 2)
    (hcone : (2 + ∑ i, a i) + 2 * L + 2 ≤ m)
    (hpar : (2 + ∑ i, a i) % 2 = (m+(k+1)) % 2) :
    ∃ Z : Target (h+1), (∀ w : Space (h+1), ∀ b : ℝ, ⟪powerProfile k w b, Z⟫_ℝ = 0) ∧
      ∀ (u : UnitNormal h) (b : ℝ), ⟪ridgeProfile k u b, Z⟫_ℝ =
        angularCarrier a u * ((-1 : ℝ) ^ (k+1) * k.factorial * offsetCarrier L m b) := by
  obtain ⟨z, hz, hc, ht, hu⟩ := angularSpace_supported hw hcone hpar (angularCarrier_mem a)
  exact ⟨realBallTest hz, realBallTest_of_chebyshev_data hk hw hz hc ht hu⟩

end ShallowSobolev
