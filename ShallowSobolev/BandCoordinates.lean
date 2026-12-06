module

public import ShallowSobolev.DyadicProjection

/-! # A distinguished coordinate on the periodic cube

A character splits into its longitudinal and transverse modes in any coordinate.
The centered chart uses a compact closed cube for continuous spline profiles and
probability Haar measure for their squared errors.
-/

@[expose] public noncomputable section

open MeasureTheory Finset UnitAddTorus Set
open scoped InnerProductSpace ENNReal

namespace ShallowSobolev

attribute [local instance] normalizedCircle normalizedCircleProbability

abbrev TransverseBox (h : ℕ) :=
  Set.Icc (fun _ : Fin h ↦ -(1 / 2 : ℝ)) (fun _ ↦ 1 / 2)

abbrev ProfileDomain (h : ℕ) := TransverseBox h × UnitAddCircle

def boundedPosition {h : ℕ} (z : UnitAddTorus (Fin h)) : TransverseBox h :=
  ⟨fun j ↦ centeredPosition (z j), by
    constructor <;> intro j
    · exact (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (z j)).property.1.le
    · have hle := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (z j)).property.2
      change ((AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (z j)).1) ≤ 1 / 2
      linarith⟩

theorem measurable_boundedPosition (h : ℕ) : Measurable (boundedPosition (h := h)) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1 / 2 : ℝ))).measurable).comp
    (measurable_pi_apply j)

def splitTorus {h : ℕ} (i : Fin (h + 1)) :
    UnitAddTorus (Fin (h + 1)) ≃ᵐ UnitAddTorus (Fin h) × UnitAddCircle :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ UnitAddCircle) i).trans MeasurableEquiv.prodComm

theorem splitTorus_preserves {h : ℕ} (i : Fin (h + 1)) :
    MeasurePreserving (splitTorus i) volume volume :=
  Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ ↦ UnitAddCircle) i)

def profileChart {h : ℕ} (i : Fin (h + 1)) (z : UnitAddTorus (Fin (h + 1))) :
    ProfileDomain h := (boundedPosition ((splitTorus i z).1), (splitTorus i z).2)

theorem measurable_profileChart {h : ℕ} (i : Fin (h + 1)) : Measurable (profileChart i) :=
  ((measurable_boundedPosition h).comp (measurable_fst.comp (splitTorus i).measurable)).prodMk
    (measurable_snd.comp (splitTorus i).measurable)

/-- Lift a continuous profile to the Hilbert space on the unsplit torus. -/
def profileLp {h : ℕ} (i : Fin (h + 1)) : C(ProfileDomain h, ℂ) →L[ℝ] PeriodicL2 (h + 1) :=
  let m : MeasurePreserving (profileChart i) volume (volume.map (profileChart i)) :=
    ⟨measurable_profileChart i, rfl⟩
  (Lp.compMeasurePreservingₗᵢ ℝ (p := 2) (profileChart i) m).toContinuousLinearMap.comp
    (ContinuousMap.toLp 2 _ ℝ)

theorem profileLp_ae {h : ℕ} (i : Fin (h + 1)) (f : C(ProfileDomain h, ℂ)) :
    profileLp i f =ᵐ[volume] fun z ↦ f (profileChart i z) := by
  let μ := volume.map (profileChart i)
  let m : MeasurePreserving (profileChart i) volume μ := ⟨measurable_profileChart i, rfl⟩
  let g := ContinuousMap.toLp 2 μ ℝ f
  exact (Lp.coeFn_compMeasurePreserving g m).trans
    (ae_of_ae_map m.measurable.aemeasurable (f.coeFn_toLp (p := 2) (𝕜 := ℝ) μ))

theorem integral_profileChart {h : ℕ} (i : Fin (h + 1))
    (F : (Fin h → ℝ) → UnitAddCircle → ℝ) (hF : Continuous (Function.uncurry F)) :
    (∫ z, F (profileChart i z).1 (profileChart i z).2) =
      ∫ x in transverseCube h, ∫ t, F x t ∂AddCircle.haarAddCircle := by
  let f : C(ProfileDomain h, ℝ) :=
    ⟨fun y ↦ F y.1.1 y.2, hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let g (z : UnitAddTorus (Fin h) × UnitAddCircle) := f (boundedPosition z.1, z.2)
  have hg : Integrable g (volume.prod volume) := by
    apply (integrable_const ‖f‖).mono'
    · apply (f.continuous.measurable.comp _).aestronglyMeasurable
      exact ((measurable_boundedPosition h).comp measurable_fst).prodMk measurable_snd
    · exact .of_forall (fun x ↦ f.norm_coe_le_norm _)
  calc
    _ = ∫ z, g z := (splitTorus_preserves i).integral_comp' g
    _ = ∫ x, ∫ t, g (x, t) ∂AddCircle.haarAddCircle := integral_prod _ hg
    _ = _ := by
      rw [integral_preimage (fun x : UnitAddTorus (Fin h) ↦ ∫ t, g (x, t) ∂AddCircle.haarAddCircle)
        (fun _ ↦ -(1 / 2 : ℝ))]
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc))
      intro x hx
      have hc : (boundedPosition (fun j ↦ ((x j : ℝ) : UnitAddCircle))).1 = x := by
        funext j
        exact AddCircle.equivIoc_coe_of_mem (hx j)
      change (∫ t, F (boundedPosition (fun j ↦ ((x j : ℝ) : UnitAddCircle))).1 t
        ∂AddCircle.haarAddCircle) = _
      rw [hc]

theorem profileLp_norm_sq {h : ℕ} (i : Fin (h + 1)) (f : C(ProfileDomain h, ℂ))
    (F : (Fin h → ℝ) → UnitAddCircle → ℂ) (hF : Continuous (Function.uncurry F))
    (he : ∀ (x : TransverseBox h) t, f (x, t) = F x t) :
    ‖profileLp i f‖ ^ 2 =
      ∫ x in transverseCube h, ∫ t, ‖F x t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  calc
    _ = ∫ z, ‖profileLp i f z‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    _ = ∫ z, ‖F (profileChart i z).1 (profileChart i z).2‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [profileLp_ae i f] with z hz
      rw [hz, he (profileChart i z).1 (profileChart i z).2]
    _ = _ := integral_profileChart i (fun x t ↦ ‖F x t‖ ^ 2) (hF.norm.pow _)

private theorem split_sum {h : ℕ} (i : Fin (h + 1)) (S : Finset (Fin (h + 1) → ℤ))
    {A : Type*} [AddCommMonoid A] (F : (Fin (h + 1) → ℤ) → A) :
    (∑ m ∈ S.image (fun l ↦ l i), ∑ ν ∈ S.image i.removeNth,
      if i.insertNth m ν ∈ S then F (i.insertNth m ν) else 0) = ∑ l ∈ S, F l := by
  classical
  let e := i.insertNthEquiv (fun _ ↦ ℤ)
  let P := (S.image (fun l ↦ l i)) ×ˢ S.image i.removeNth
  have hsub : S ⊆ P.image e := by
    intro l hl
    refine mem_image.mpr ⟨(l i, i.removeNth l), mem_product.mpr ⟨mem_image_of_mem _ hl,
      mem_image_of_mem _ hl⟩, i.insertNth_self_removeNth l⟩
  change (∑ m ∈ _, ∑ ν ∈ _, if e (m, ν) ∈ S then F (e (m, ν)) else 0) = _
  rw [← sum_product']
  change (∑ x ∈ P, (fun l ↦ if l ∈ S then F l else 0) (e x)) = _
  rw [← sum_image (f := fun l ↦ if l ∈ S then F l else 0) e.injective.injOn, ← sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨And.right, fun hx ↦ ⟨hsub hx, hx⟩⟩

def sliceCoefficient {h : ℕ} (i : Fin (h + 1)) (S : Finset (Fin (h + 1) → ℤ))
    (c : (Fin (h + 1) → ℤ) → ℂ) (m : ℤ) (ν : Fin h → ℤ) : ℂ :=
  if i.insertNth m ν ∈ S then c (i.insertNth m ν) else 0

theorem split_coefficient_energy {h : ℕ} (i : Fin (h + 1)) (S : Finset (Fin (h + 1) → ℤ))
    (c : (Fin (h + 1) → ℤ) → ℂ) :
    (∑ m ∈ S.image (fun l ↦ l i), ∑ ν ∈ S.image i.removeNth, ‖sliceCoefficient i S c m ν‖ ^ 2) =
      ∑ l ∈ S, ‖c l‖ ^ 2 := by
  classical
  rw [← split_sum i S (fun l ↦ ‖c l‖ ^ 2)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro ν _
  by_cases hx : i.insertNth m ν ∈ S <;> simp [sliceCoefficient, hx]

theorem character_insertNth {h : ℕ} (i : Fin (h + 1)) (m : ℤ) (ν : Fin h → ℤ)
    (z : UnitAddTorus (Fin (h + 1))) :
    mFourier (i.insertNth m ν) z = fourier m (z i) * mFourier ν (i.removeNth z) := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [i.prod_univ_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]

theorem split_polynomial {h : ℕ} (i : Fin (h + 1)) (S : Finset (Fin (h + 1) → ℤ))
    (c : (Fin (h + 1) → ℤ) → ℂ) (z : UnitAddTorus (Fin (h + 1))) :
    bandPolynomial (S.image (fun l ↦ l i)) (S.image i.removeNth) (sliceCoefficient i S c)
      (profileChart i z).1 (profileChart i z).2 = ∑ l ∈ S, c l * mFourier l z := by
  classical
  rw [← split_sum i S (fun l ↦ c l * mFourier l z)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro ν _
  have hchart : (fun j ↦ (((profileChart i z).1.1 j : ℝ) : UnitAddCircle)) = i.removeNth z := by
    funext j
    exact AddCircle.coe_equivIoc
  change sliceCoefficient i S c m ν * fourier m (z i) * _ = _
  rw [hchart, character_insertNth]
  by_cases hx : i.insertNth m ν ∈ S <;> simp [sliceCoefficient, hx, mul_assoc]

theorem projection_ae {d : ℕ} (S : Finset (Fin d → ℤ)) (U : PeriodicL2 d) :
    fourierProjection S U =ᵐ[volume] fun z ↦ ∑ l ∈ S, mFourierCoeff U l * mFourier l z := by
  let f : C(UnitAddTorus (Fin d), ℂ) := ∑ l ∈ S, mFourierCoeff U l • mFourier l
  have he : fourierProjection S U = ContinuousMap.toLp 2 volume ℂ f := by
    simp only [f, map_sum, map_smul, fourierProjection, mFourierLp]
  rw [he]
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with z hz
  simp only [hz, f, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- A neuron on centered split coordinates pulled back to the physical ball.
Reordering and dilating the input preserve the width. -/
def Network.fromSplit {h n : ℕ} (G : Network (h + 1) n) (i : Fin (h + 1)) (T : ℝ) :
    Network (h + 1) n := fun j ↦
  { G j with
    weight := WithLp.toLp 2
      (i.insertNth ((G j).weight 0 / T) (fun a ↦ (G j).weight a.succ / T)) }

theorem Network.fromSplit_eval {h n : ℕ} (G : Network (h + 1) n) (i : Fin (h + 1)) (T : ℝ)
    (k : ℕ) (x : Space (h + 1)) :
    (G.fromSplit i T).eval k x = G.eval k (bandInput (x i / T) (fun j ↦ x (i.succAbove j) / T)) := by
  apply sum_congr rfl
  intro j _
  have hh : ⟪((G.fromSplit i T) j).weight, x⟫_ℝ =
      ⟪(G j).weight, bandInput (x i / T) (fun a ↦ x (i.succAbove a) / T)⟫_ℝ := by
    simp only [fromSplit, bandInput, PiLp.inner_apply, Real.inner_apply]
    rw [i.sum_univ_succAbove, Fin.sum_univ_succ]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.cons_zero, Fin.cons_succ]
    congr 1
    · ring
    · apply sum_congr rfl
      intro a _
      ring
  simp only [Neuron.eval]
  rw [hh]
  rfl

theorem normalized_on_ball {d : ℕ} {T : ℝ} (hT : 4 ≤ T) {x : Space d}
    (hx : x ∈ Metric.ball 0 1) (i : Fin d) :
    x i / T ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
  have ht : 0 < T := by linarith
  have hn := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs, abs_le] at hn
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact ⟨(lt_div_iff₀ ht).mpr (by linarith [hn.1]), (div_le_iff₀ ht).mpr (by linarith [hn.2])⟩

theorem torus_ae_on_ball {d : ℕ} {T : ℝ} (hT : 4 ≤ T) {p : UnitAddTorus (Fin d) → Prop}
    (hp : ∀ᵐ z ∂volume, p z) : ∀ᵐ x ∂ballVolume d, p (toTorus T x) := by
  apply ae_of_ae_map (measurable_toTorus d T).aemeasurable
  exact (Measure.ae_smul_measure hp (ENNReal.ofReal (T ^ d))).filter_mono
    (ae_mono (toTorus_ball_map_le hT))

theorem split_network_toBall {h n k : ℕ} (i : Fin (h + 1)) {T : ℝ} (hT : 4 ≤ T)
    (f : C(ProfileDomain h, ℂ)) (G : Network (h + 1) n)
    (hG : ∀ t : ℝ, |t| ≤ 1 / 2 → ∀ x : TransverseBox h, x.1 ∈ transverseCube h →
      G.eval k (bandInput t x.1) = (f (x, (t : UnitAddCircle))).re) :
    torusToBall (h + 1) hT (profileLp i f) = (G.fromSplit i T).toLp k := by
  apply Lp.ext
  filter_upwards [torusToBall_ae hT (profileLp i f), torus_ae_on_ball hT (profileLp_ae i f),
    (G.fromSplit i T).coeFn_toLp k, ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet]
    with x hf hp hn hx
  rw [hf, hp, hn, Network.fromSplit_eval]
  let b := (profileChart i (toTorus T x)).1
  have hb : b.1 = fun j ↦ x (i.succAbove j) / T := by
    funext j
    exact AddCircle.equivIoc_coe_of_mem (normalized_on_ball hT hx _)
  have hm : b.1 ∈ transverseCube h := by
    rw [hb]
    exact fun j ↦ normalized_on_ball hT hx _
  have ht := normalized_on_ball hT hx i
  have ht' : |x i / T| ≤ 1 / 2 := abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩
  have hpair : profileChart i (toTorus T x) = (b, ((x i / T : ℝ) : UnitAddCircle)) := rfl
  rw [hpair]
  simpa only [hb] using (hG (x i / T) ht' b hm).symm

end ShallowSobolev
