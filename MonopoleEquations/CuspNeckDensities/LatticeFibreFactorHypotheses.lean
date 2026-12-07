import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
import MonopoleEquations.QuotientGluingModel.CutoffSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

structure AdmissibilityHypotheses (P : LengthIndependentData) : Prop where
  isAdmissible : P.IsAdmissible
  coordinateFamilySpec : P.CoordinateFamilySpec
  modulusChangeSpec : P.ModulusChangeSpec
  cuspDepthProperties : P.CuspDepthProperties
  punctureEstimatesHold : PunctureEstimatesHold
  twoArtanhHalfProperties : TwoArtanhHalfProperties
  neckRescaleProperties : NeckRescalingFamilyProperties

variable {P : LengthIndependentData}

lemma twenty_le_initialDepth_and_baseModulus_ge (h : AdmissibilityHypotheses P) : 20 ≤ P.constants.initialDepth ∧ 100 * (P.constants.initialDepth + 3) ≤ P.baseModulus := by
  have := h.isAdmissible.twenty_le_initialDepth; have := h.isAdmissible.one_le_lengthOffset; have := h.isAdmissible.initialDepth_add_two_le_terminalDepth; have := h.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le
  constructor <;> linarith

lemma two_thousand_le_baseModulus (h : AdmissibilityHypotheses P) : 2000 ≤ P.baseModulus := by have := twenty_le_initialDepth_and_baseModulus_ge h; linarith

lemma unitVector_neg (z : ℂ) : unitVector (-z) = -unitVector z := by simp [unitVector, neg_div]

lemma unitVector_inv (z : ℂ) : unitVector z⁻¹ = (unitVector z)⁻¹ := by
  simp only [unitVector, norm_inv, Complex.ofReal_inv]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]

lemma unitVector_ofReal_mul_of_pos (a : ℝ) (ha : 0 < a) (z : ℂ) : unitVector ((a : ℂ) * z) = unitVector z := by
  simp only [unitVector, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.ofReal_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hz)
  field_simp

lemma unitVector_conj (z : ℂ) : unitVector (conj z) = conj (unitVector z) := by
  simp [unitVector, map_div₀, Complex.conj_ofReal]

lemma unitVector_ne_zero {z : ℂ} (hz : z ≠ 0) : unitVector z ≠ 0 := by
  unfold unitVector
  have : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hz)
  exact div_ne_zero hz this

lemma unitVector_one : unitVector 1 = 1 := by simp [unitVector]

lemma contDiffAt_ofReal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

lemma contDiffAt_unitVector {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitVector z := by
  unfold unitVector
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z := contDiffAt_norm ℝ hz
  have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hz)
  have := (contDiffAt_id (𝕜 := ℝ) (x := z)).mul ((contDiffAt_ofReal_comp hn).inv hz')
  simpa [div_eq_mul_inv] using this

lemma contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z := by
  unfold logNorm
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)

lemma twistCoordinate_sub_one {η : ℂ} (h : 2 * η + 1 ≠ 0) : twistCoordinate η - 1 = -2 / (2 * η + 1) := by
  unfold twistCoordinate; field_simp; ring

lemma two_mul_norm_sub_one_le_norm_two_mul_add_one {η : ℂ} : 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
  have := norm_sub_norm_le (2 * η) (-1)
  simp only [sub_neg_eq_add, norm_neg, norm_one, norm_mul, Complex.norm_ofNat] at this
  linarith

lemma norm_twistCoordinate_sub_one_le_of_le_norm {η : ℂ} (hη : 1000 ≤ ‖η‖) : 2 * η + 1 ≠ 0 ∧ ‖twistCoordinate η - 1‖ ≤ 1 / 999 := by
  have h1 := two_mul_norm_sub_one_le_norm_two_mul_add_one (η := η)
  have hp : 0 < ‖2 * η + 1‖ := by linarith
  have hne : 2 * η + 1 ≠ 0 := norm_pos_iff.1 hp
  refine ⟨hne, ?_⟩
  rw [twistCoordinate_sub_one hne, norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ hp]
  linarith

lemma norm_twistCoordinate_bounds_of_le_norm {η : ℂ} (hη : 1000 ≤ ‖η‖) : 998 / 999 ≤ ‖twistCoordinate η‖ ∧ ‖twistCoordinate η‖ ≤ 1000 / 999 := by
  have h := (norm_twistCoordinate_sub_one_le_of_le_norm hη).2
  have a := norm_sub_norm_le (twistCoordinate η) 1
  have b := norm_sub_norm_le 1 (twistCoordinate η)
  rw [norm_sub_rev] at b
  simp only [norm_one] at a b
  constructor <;> linarith

lemma abs_logNorm_le_of_norm_mem {z : ℂ} (a : 98 / 100 ≤ ‖z‖) (b : ‖z‖ ≤ 102 / 100) : |logNorm z| ≤ 1 / 10 := by
  unfold logNorm
  have hp : 0 < ‖z‖ := by linarith
  rw [abs_le]; constructor
  · have : Real.exp (-(1 / 10)) ≤ ‖z‖ := by
      have h2 : Real.exp (-(1/10)) * Real.exp (1/10) = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.add_one_le_exp ((1 / 10) : ℝ)
      nlinarith [Real.exp_pos (-(1/10) : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this; linarith
  · have := Real.add_one_le_exp ((1 / 10) : ℝ)
    have : ‖z‖ ≤ Real.exp (1 / 10) := by linarith
    have := Real.log_le_log hp this
    rw [Real.log_exp] at this; linarith

lemma abs_logNorm_twistCoordinate_le {η : ℂ} (hη : 1000 ≤ ‖η‖) : |logNorm (twistCoordinate η)| ≤ 1 / 10 := by
  obtain ⟨a, b⟩ := norm_twistCoordinate_bounds_of_le_norm hη
  exact abs_logNorm_le_of_norm_mem (by linarith) (by linarith)

lemma localCoordAtOne_twistCoordinate {η : ℂ} (h : 2 * η + 1 ≠ 0) (h0 : η ≠ 0) : localCoordAtOne (twistCoordinate η) = -1 / η := by
  unfold localCoordAtOne twistCoordinate
  have : (2 * η - 1) / (2 * η + 1) + 1 = 4 * η / (2 * η + 1) := by field_simp; ring
  rw [this]
  field_simp
  ring

lemma eq_one_add_twistCoordinate_div {η : ℂ} (h : 2 * η + 1 ≠ 0) : η = (1 + twistCoordinate η) / (2 * (1 - twistCoordinate η)) := by
  unfold twistCoordinate
  have e1 : 1 - (2 * η - 1) / (2 * η + 1) = 2 / (2 * η + 1) := by field_simp; ring
  have e2 : 1 + (2 * η - 1) / (2 * η + 1) = 4 * η / (2 * η + 1) := by field_simp; ring
  rw [e1, e2]
  have h' : η * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h
  field_simp [h]
  ring

section
variable (h : AdmissibilityHypotheses P) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A')
include h hA hA'

lemma strictMono_lineNeckRescale : StrictMono (lineNeckRescale P.profile P.profileInv A A') :=
  strictMono_of_deriv_pos fun x => (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.1 x).2.2.1

lemma lineNeckRescale_eq_self_of_le {x : ℝ} (hx : x ≤ min A A' / 4) : lineNeckRescale P.profile P.profileInv A A' x = x :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.1 hx

lemma lineNeckRescale_eq_sub_add_of_le {x : ℝ} (hx : A - min A A' / 4 ≤ x) : lineNeckRescale P.profile P.profileInv A A' x = x - A + A' :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.2.1 hx

lemma periodicNeckRescale_add_int_mul (x : ℝ) (j : ℤ) : periodicNeckRescale P.profile P.profileInv A A' (x + j * A) = periodicNeckRescale P.profile P.profileInv A A' x + j * A' :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.1 j

lemma periodicNeckRescale_eq_lineNeckRescale {x : ℝ} (h1 : -(min A A' / 4) ≤ x) (h2 : x ≤ A + min A A' / 4) :
    periodicNeckRescale P.profile P.profileInv A A' x = lineNeckRescale P.profile P.profileInv A A' x :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.2.2.1 h1 h2

lemma lineNeckRescale_mem_Icc_of_mem_Icc {x : ℝ} (h1 : min A A' / 4 ≤ x) (h2 : x ≤ A - min A A' / 4) :
    min A A' / 4 ≤ lineNeckRescale P.profile P.profileInv A A' x ∧ lineNeckRescale P.profile P.profileInv A A' x ≤ A' - min A A' / 4 := by
  have m := strictMono_lineNeckRescale h hA hA'
  constructor
  · have := m.monotone h1
    rwa [lineNeckRescale_eq_self_of_le h hA hA' le_rfl] at this
  · have := m.monotone h2
    rwa [lineNeckRescale_eq_sub_add_of_le h hA hA' le_rfl, show A - min A A' / 4 - A + A' = A' - min A A' / 4 by ring] at this

lemma radialNeckRescale_ne_zero_and_polar {ζ : ℂ} (hz : ζ ≠ 0) : radialNeckMap P.profile P.profileInv A A' ζ ≠ 0 ∧
    -logNorm (radialNeckMap P.profile P.profileInv A A' ζ) = lineNeckRescale P.profile P.profileInv (2 * A) (2 * A') (-logNorm ζ) ∧ unitVector (radialNeckMap P.profile P.profileInv A A' ζ) = unitVector ζ :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.1 hz

lemma radialNeckRescale_eq_mul_of_norm_le {ζ : ℂ} (hz : ‖ζ‖ ≤ Real.exp (-(2 * A) + min A A' / 2)) :
    radialNeckMap P.profile P.profileInv A A' ζ = ζ * Real.exp (2 * A - 2 * A') :=
  (((h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.2.2 hz

end

end MonopoleEquations.LatticeFibreFactor
