import MonopoleEquations.PhaseTransitionEnergy.ReferencePotential
import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

def toQuaternion (v : RealFourSpace) : ℍ := ⟨v 0, v 1, v 2, v 3⟩

@[simp] theorem toQuaternion_re (v : RealFourSpace) : (toQuaternion v).re = v 0 := rfl
@[simp] theorem toQuaternion_imI (v : RealFourSpace) : (toQuaternion v).imI = v 1 := rfl
@[simp] theorem toQuaternion_imJ (v : RealFourSpace) : (toQuaternion v).imJ = v 2 := rfl
@[simp] theorem toQuaternion_imK (v : RealFourSpace) : (toQuaternion v).imK = v 3 := rfl

theorem eq_of_toQuaternion_eq {v w : RealFourSpace} (h : toQuaternion v = toQuaternion w) : v = w := by
  have h0 := congrArg (fun z : ℍ => z.re) h
  have h1 := congrArg (fun z : ℍ => z.imI) h
  have h2 := congrArg (fun z : ℍ => z.imJ) h
  have h3 := congrArg (fun z : ℍ => z.imK) h
  simp only [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK] at h0 h1 h2 h3
  ext i; fin_cases i <;> assumption

def ofQuaternion (z : ℍ) : RealFourSpace := WithLp.toLp 2 ![z.re, z.imI, z.imJ, z.imK]

theorem toQuaternion_ofQuaternion (z : ℍ) : toQuaternion (ofQuaternion z) = z := by
  ext <;> simp [toQuaternion, ofQuaternion]

theorem toQuaternion_neg (v : RealFourSpace) : toQuaternion (-v) = -toQuaternion v := by ext <;> simp [toQuaternion] <;> rfl

theorem toQuaternion_leftRightMulCLM (p q : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM p q v) = p * toQuaternion v * star q := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK] <;>
  simp [toQuaternion, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionMk, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem toQuaternion_cotangentTensorMap_leftRightMulCLM (p q : ℍ) (v : RealFourSpace) :
    toQuaternion (pullbackTensorMap (leftRightMulCLM p q) (1 : ℝ →L[ℝ] ℝ) v) = star p * toQuaternion v * q := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK] <;>
  simp [toQuaternion, pullbackTensorMap, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionMk, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem toQuaternion_complexStructure (v : RealFourSpace) : toQuaternion (complexStructure v) = imaginaryUnits 0 * toQuaternion v := by
  rw [complexStructure, toQuaternion_leftRightMulCLM, star_one, mul_one]

theorem star_mul_self_eq_one_of_norm_eq_one {Q : ℍ} (hQ : ‖Q‖ = 1) : star Q * Q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hQ]; simp

theorem mul_star_self_eq_one_of_norm_eq_one {Q : ℍ} (hQ : ‖Q‖ = 1) : Q * star Q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hQ]; simp

def MemSpanOneI (z : ℍ) : Prop := z.imJ = 0 ∧ z.imK = 0
def MemSpanJK (z : ℍ) : Prop := z.re = 0 ∧ z.imI = 0

theorem memSpanOneI_or_memSpanJK_of_normalizesComplexStructure {P Q : ℍ} (hQ : ‖Q‖ = 1) (h : NormalizesComplexStructure (leftRightMulCLM (star P) (star Q))) :
    MemSpanOneI P ∨ MemSpanJK P := by
  have hQQ := star_mul_self_eq_one_of_norm_eq_one hQ
  rcases h with h | h
  · left
    have := congrArg toQuaternion (h (ofQuaternion (star Q)))
    rw [toQuaternion_leftRightMulCLM, toQuaternion_complexStructure, toQuaternion_complexStructure, toQuaternion_leftRightMulCLM, toQuaternion_ofQuaternion, star_star] at this
    have h' : star P * imaginaryUnits 0 = imaginaryUnits 0 * star P := by
      calc star P * imaginaryUnits 0 = star P * (imaginaryUnits 0 * star Q) * Q := by
            rw [mul_assoc (star P), mul_assoc (imaginaryUnits 0), hQQ, mul_one]
        _ = imaginaryUnits 0 * (star P * star Q * Q) := this
        _ = imaginaryUnits 0 * star P := by rw [mul_assoc (star P), hQQ, mul_one]
    have a := congrArg (fun z : ℍ => z.imJ) h'
    have b := congrArg (fun z : ℍ => z.imK) h'
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at a b
    simp [imaginaryUnits, quaternionMk] at a b
    constructor <;> linarith
  · right
    have := congrArg toQuaternion (h (ofQuaternion (star Q)))
    rw [toQuaternion_leftRightMulCLM, toQuaternion_complexStructure, toQuaternion_neg, toQuaternion_complexStructure, toQuaternion_leftRightMulCLM, toQuaternion_ofQuaternion, star_star] at this
    have h' : star P * imaginaryUnits 0 = -(imaginaryUnits 0 * star P) := by
      calc star P * imaginaryUnits 0 = star P * (imaginaryUnits 0 * star Q) * Q := by
            rw [mul_assoc (star P), mul_assoc (imaginaryUnits 0), hQQ, mul_one]
        _ = -(imaginaryUnits 0 * (star P * star Q * Q)) := this
        _ = -(imaginaryUnits 0 * star P) := by rw [mul_assoc (star P), hQQ, mul_one]
    have a := congrArg (fun z : ℍ => z.re) h'
    have b := congrArg (fun z : ℍ => z.imI) h'
    simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.re_mul, Quaternion.imI_mul] at a b
    simp [imaginaryUnits, quaternionMk] at a b
    constructor <;> linarith

theorem sum_sq_components_eq_one_of_norm_eq_one {P : ℍ} (hP : ‖P‖ = 1) : P.re ^ 2 + P.imI ^ 2 + P.imJ ^ 2 + P.imK ^ 2 = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self P
  rw [hP, Quaternion.normSq_def'] at h
  linarith

def IsSignOfTransition (ε : ℝ) (P : ℍ) : Prop := (ε = 1 ∧ MemSpanOneI P) ∨ (ε = -1 ∧ MemSpanJK P)

theorem re_mul_mul_star_of_norm_eq_one {P : ℍ} (hP : ‖P‖ = 1) (z : ℍ) : (P * z * star P).re = z.re := by
  have hn := sum_sq_components_eq_one_of_norm_eq_one hP
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination z.re * hn

theorem imI_mul_mul_star_of_isSignOfTransition {P : ℍ} {ε : ℝ} (hP : ‖P‖ = 1) (h : IsSignOfTransition ε P) (z : ℍ) :
    (P * z * star P).imI = ε * z.imI := by
  have hn := sum_sq_components_eq_one_of_norm_eq_one hP
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rw [h1, h2] at hn ⊢; linear_combination z.imI * hn
  · rw [h1, h2] at hn ⊢; linear_combination -z.imI * hn

theorem mul_imaginaryUnits_zero_mul_star {P : ℍ} {ε : ℝ} (hP : ‖P‖ = 1) (h : IsSignOfTransition ε P) :
    P * imaginaryUnits 0 * star P = ε • imaginaryUnits 0 := by
  have hn := sum_sq_components_eq_one_of_norm_eq_one hP
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
  · rw [h1, h2] at hn
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
    simp [imaginaryUnits, quaternionMk, h1, h2] <;>
    first | ring1 | linear_combination hn | linear_combination -hn | linear_combination 2 * hn |
      linear_combination -2 * hn

theorem mul_smul_imaginaryUnits_zero_mul_star {P : ℍ} {ε : ℝ} (hP : ‖P‖ = 1) (h : IsSignOfTransition ε P) (t : ℝ) :
    P * (t • imaginaryUnits 0) * star P = (ε * t) • imaginaryUnits 0 := by
  rw [mul_smul_comm, smul_mul_assoc, mul_imaginaryUnits_zero_mul_star hP h, smul_smul, mul_comm]

theorem imaginaryUnits_zero_mul_eq_smul_mul {P : ℍ} {ε : ℝ} (h : IsSignOfTransition ε P) : imaginaryUnits 0 * P = ε • (P * imaginaryUnits 0) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
  · ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul] <;>
    simp [imaginaryUnits, quaternionMk, h1, h2]

theorem mul_self_eq_one_of_isSignOfTransition {ε : ℝ} {P : ℍ} (h : IsSignOfTransition ε P) : ε * ε = 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem memSpanOneI_mul_star {a b : ℍ} (hb : (MemSpanOneI a ∧ MemSpanOneI b) ∨ (MemSpanJK a ∧ MemSpanJK b)) :
    MemSpanOneI (b * star a) := by
  rcases hb with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;>
  · constructor <;> simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> rw [a1, a2, b1, b2] <;> ring

theorem mul_star_comm_of_memSpanOneI_of_re_eq_zero {a b : ℍ} (ha : MemSpanOneI a) (ha0 : a.re = 0) (hb : MemSpanOneI b) (hb0 : b.re = 0) :
    b * star a = a * star b := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    rw [a1, a2, b1, b2, ha0, hb0] <;> ring

theorem eq_imI_smul_of_memSpanOneI_of_re_eq_zero {w : ℍ} (h : MemSpanOneI w) (h0 : w.re = 0) : w = w.imI • imaginaryUnits 0 := by
  obtain ⟨h1, h2⟩ := h
  ext <;> simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [imaginaryUnits, quaternionMk, h1, h2, h0]

theorem norm_mul_mul_star_of_norm_eq_one {P : ℍ} (hP : ‖P‖ = 1) (z : ℍ) : ‖P * z * star P‖ = ‖z‖ := by
  rw [norm_mul, norm_mul, norm_star, hP]; ring

theorem imI_eq_inner_imaginaryUnits_zero (z : ℍ) : z.imI = ⟪imaginaryUnits 0, z⟫ := QuaternionicConnectionTensor.imCoords_eq_inner z 0

theorem re_eq_inner_one (z : ℍ) : z.re = ⟪(1 : ℍ), z⟫ := by
  rw [Quaternion.inner_def]; simp

theorem imJ_eq_inner_imaginaryUnits_one (z : ℍ) : z.imJ = ⟪imaginaryUnits 1, z⟫ := QuaternionicConnectionTensor.imCoords_eq_inner z 1
theorem imK_eq_inner_imaginaryUnits_two (z : ℍ) : z.imK = ⟪imaginaryUnits 2, z⟫ := QuaternionicConnectionTensor.imCoords_eq_inner z 2

end QuaternionTransitionSign
end MonopoleEquations
