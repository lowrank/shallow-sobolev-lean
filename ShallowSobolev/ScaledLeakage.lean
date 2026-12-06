module

public import ShallowSobolev.WindowScales
public import ShallowSobolev.BandPairing

/-! # Choosing one moment order for all Fourier leakage estimates -/

@[expose] public noncomputable section

open MeasureTheory Finset Set UnitAddTorus
open scoped Real

namespace ShallowSobolev

def weightDegree (h p : ℕ) := 3*(h*p+1)

def leakageDegree (h p t : ℕ) := weightDegree h p + 2*windowExponent h p*(t+2)+2

def gridOrder (h p l t : ℕ) := leakageDegree h p t + 5*h + 12 + 4*(h+1) + 9*(t+2*(h+1)) +
  (12+2*windowExponent h p)*p + weightDegree h p + l+p+10

theorem pow_div_gain {x : ℝ} (hx : 1≤x) {a b R : ℕ} (hR : a+b≤R) :
    x^a*(1/x)^R≤1/x^b := by
  have hp := zero_lt_one.trans_le hx
  rw [one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),one_mul,← pow_add]
  exact pow_le_pow_right₀ hx hR

theorem scaled_band_leakage (h p l t : ℕ) :
    let R := gridOrder h p l t
    let b := leakageDegree h p t
    ∃ C : ℝ, 0≤C ∧ ∀ {W q : ℕ} (_hW : 4≤W) (_hC : C≤W) (_hπ : 8*Real.pi≤W) (_hq : W≤q) (_hq' : q≤W^3),
      ∀ [NeZero (W^5)] (G : OffsetGrouping (W^11) q) (F : Finset (GridCell h (W^5) (W^11))) (L : ℕ), 8*(4+2*L)≤q →
      ∀ {B₀ : ℝ}, 0≤B₀ → B₀≤W → ∀ (B : GridCell h (W^5) (W^11) → C(UnitAddCircle,ℂ)),
      (∀ C m, ‖fourierCoeff (B C) m‖≤(B₀/(W:ℝ)^11)*min 1 ((|-2*Real.pi*m|/(W:ℝ)^11)^R)) →
      ∀ (ζ : Space h), (∑ j, |ζ j|)≤1/32 → ∀ T,
        ((∀ v∈T, |(v (Fin.last h):ℝ)|≤(W:ℝ)^8) → weightedSpectrum T t (G.correction F R B ζ)≤1/(W:ℝ)^b) ∧
        ((∀ v∈T, ¬inTestCone L v) → weightedSpectrum T t (G.main F R ζ-G.correction F R B ζ)≤3/(W:ℝ)^b) := by
  intro R b
  obtain ⟨C,hC,HC⟩ := grid_band_leakage h t R
  refine ⟨C,hC,?_⟩
  intro W q hW hc hπ hq hq' _ G F L hL B₀ hB₀ hB₁ B hB ζ hζ T
  let x : ℝ := W
  have hx₄ : 4≤x := by dsimp [x]; exact_mod_cast hW
  have hx : 1≤x := by linarith
  have hp : 0<x := by linarith
  have hpw (a b : ℕ) (hh : a≤b) := pow_le_pow_right₀ hx hh
  have hnat : 1≤W := by omega
  have h₁ (a : ℕ) (ha : 1≤a) : x≤x^a := by simpa using hpw 1 a ha
  have hq₁ : x≤(q:ℝ) := by dsimp [x]; exact_mod_cast hq
  have hq₃ : (q:ℝ)≤x^3 := by dsimp [x]; exact_mod_cast hq'
  let d := h+1
  let v := x^11
  let size := ((2*q+1:ℕ):ℝ)^d
  let A := (x^5)^h*v*(size*C*(B₀/v))
  let a := 5*h+12+4*d
  let u := t+2*d
  have hs : size≤x^(4*d) := by
    have hqw : 2*(q:ℝ)+1≤3*x^3 := by linarith [one_le_pow₀ hx (n := 3)]
    have hh : 3*x^3≤x^4 := by rw [pow_succ x 3]; nlinarith [mul_nonneg (by linarith : 0≤x-3) (pow_nonneg hp.le 3)]
    dsimp only [size]; push_cast; rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hqw.trans hh) d
  have hB : ∀ C m, ‖fourierCoeff (B C) m‖≤B₀/v*min 1 ((|-2*Real.pi*m|/v)^R) := hB
  have hA₀ : 0≤A := by dsimp [A,size,v]; positivity
  have hA : A≤x^a := by
    have hbb : B₀/v≤1 := (div_le_one (pow_pos hp _)).mpr (hB₁.trans (h₁ 11 (by decide)))
    calc
      _ ≤ (x^5)^h*v*(x^(4*d)*x*1) := by
        dsimp only [A]
        gcongr
      _ = _ := by dsimp only [v,a]; simp only [← pow_mul,mul_one,← pow_succ,← pow_add]; congr 1; omega
  have hsum : x^8+x^5≤x^9 := by
    rw [pow_succ x 8]
    nlinarith [hpw 5 8 (by decide),mul_nonneg (by linarith : 0≤x-2) (pow_nonneg hp.le 8)]
  have hrlo : 8*Real.pi*x^8/v≤1/x := by
    rw [div_le_div_iff₀ (pow_pos hp 11) hp,one_mul]
    calc
      _ ≤ x*x^8*x := by gcongr
      _ = x^10 := by ring
      _ ≤ _ := hpw _ _ (by decide)
  have hrhi : x^5/x^8≤1/x := by
    rw [div_le_div_iff₀ (pow_pos hp _) hp,one_mul,← pow_succ]; exact hpw _ _ (by decide)
  have hpow (z y : ℝ) (hz : 0≤z) (hy : 0≤y) (hz' : z≤x^9) (hy' : y≤1/x) :
      A*z^u*y^R≤1/x^b := by
    calc
      _ ≤ x^a*(x^9)^u*(1/x)^R := by gcongr
      _ = x^(a+9*u)*(1/x)^R := by rw [pow_add x a,pow_mul]
      _ ≤ _ := pow_div_gain hx (by dsimp [R,gridOrder,a,b,d,u]; omega)
  have hlo := hpow (x^8+x^5) _ (by positivity) (by dsimp [v]; positivity) hsum hrlo
  have hhi := hpow (x^5) _ (by positivity) (by positivity) (hpw 5 9 (by decide)) hrhi
  have hQ : (G.Q:ℝ)≤v := by
    have HH : G.Q≤W^11 := (Nat.le_mul_of_pos_left G.Q G.positive).trans_eq G.total
    dsimp [v,x]; exact_mod_cast HH
  have hmain : (G.Q:ℝ)*(size*C/(q:ℝ)^R)≤1/x^b := by
    calc
      _ ≤ v*(x^(4*d)*x/x^R) := by
        gcongr
      _ = x^(11+4*d+1)*(1/x)^R := by dsimp only [v]; rw [one_div_pow,pow_succ,pow_add]; ring
      _ ≤ _ := pow_div_gain hx (by dsimp [R,gridOrder,b,d]; omega)
  have pull {V : ℕ} (G : OffsetGrouping V q) {K : ℕ} [NeZero K] (F : Finset (GridCell h K V)) (B : GridCell h K V → C(UnitAddCircle,ℂ))
      (hK : 3≤K) (hq₀ : 0<q) (hBH : ∀ C m, ‖fourierCoeff (B C) m‖≤(B₀/v)*min 1 ((|-2*Real.pi*m|/(V:ℝ))^R)) :
      let H := x^8
      let AA := (K:ℝ)^h*(V:ℝ)*(size*C*(B₀/v))
      ((∀ v∈T, |(v (Fin.last h):ℝ)|≤H) → weightedSpectrum T t (G.correction F R B ζ)≤AA*(H+K)^u*(8*Real.pi*H/V)^R) ∧
      ((∀ v∈T, ¬inTestCone L v) → weightedSpectrum T t (G.main F R ζ-G.correction F R B ζ)≤G.Q*(size*C/(q:ℝ)^R)+
        AA*(H+K)^u*(8*Real.pi*H/V)^R+AA*(K:ℝ)^u*((K:ℝ)/H)^R) := by
    rcases G with ⟨D,Q,rfl,hD,hD',hD₀,hQc⟩
    let : NeZero D := ⟨hD₀.ne'⟩
    let : NeZero Q := ⟨by omega⟩
    exact HC hK F L q R hq₀ hD hL (x^8) (B₀/v) (one_le_pow₀ hx) (div_nonneg hB₀ (pow_nonneg hp.le _))
      (hq₃.trans (hpw 3 8 (by decide))) B hBH ζ hζ T
  have hh := pull G F B (hW.trans (by simpa using Nat.pow_le_pow_right hnat (show 1≤5 by decide)) |> (show 3≤4 by decide).trans)
    (by omega) (fun C m ↦ by simpa only [Nat.cast_pow] using hB C m)
  simp only [Nat.cast_pow] at hh
  exact ⟨fun ht ↦ (hh.1 ht).trans hlo,fun ht ↦ (hh.2 ht).trans ((add_le_add (add_le_add hmain hlo) hhi).trans_eq (by dsimp only [x]; ring))⟩

end ShallowSobolev
