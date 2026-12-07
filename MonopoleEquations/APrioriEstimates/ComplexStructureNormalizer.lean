import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.LeftMultiplicationQuaternionRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul

theorem transA_apply_eq_of_apply_eq {r s : ℕ} (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) {A A' : GaugePotential r s} {x : RealFourSpace}
    (h : A (ψ x) = A' (ψ x)) : transitionPotential e ψ k A x = transitionPotential e ψ k A' x := by
  simp only [transitionPotential, gaugeTransform, pullbackPotential, h]

theorem diagonalGaugeElement_mul (p q p' q' : ℍ) : diagonalGaugeElement p q * diagonalGaugeElement p' q' = diagonalGaugeElement (p * p') (q * q') := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;>
    fin_cases i <;> simp [diagonalGaugeElement]

theorem star_mul_self_eq_one_and_mul_star_self_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  exact ⟨by rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp,
    by rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp⟩

theorem diagonalGaugeElement_mem_unitary {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : diagonalGaugeElement p q ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨a1, a2⟩ := star_mul_self_eq_one_and_mul_star_self_eq_one hp
  obtain ⟨b1, b2⟩ := star_mul_self_eq_one_and_mul_star_self_eq_one hq
  rw [Unitary.mem_iff]
  constructor
  · refine Prod.ext a1 (Prod.ext b1 (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;>
      fin_cases i <;> simp [diagonalGaugeElement, a1]
  · refine Prod.ext a2 (Prod.ext b2 (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;>
      fin_cases i <;> simp [diagonalGaugeElement, a2]

theorem eq_or_eq_neg_of_leftRightMulCLM_eq [Fact LeftRightMulIsDoubleCover] {a b a' b' : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha' : ‖a'‖ = 1)
    (hb' : ‖b'‖ = 1) (h : leftRightMulCLM a b = leftRightMulCLM a' b') : (a = a' ∧ b = b') ∨ (a = -a' ∧ b = -b') := by
  have hu : ‖star a' * a‖ = 1 := by rw [norm_mul, norm_star, ha, ha', one_mul]
  have hv : ‖star b' * b‖ = 1 := by rw [norm_mul, norm_star, hb, hb', one_mul]
  have e1 : leftRightMulCLM (star a' * a) (star b' * b) = 1 := by
    rw [leftRightMulCLM_mul, h, ← leftRightMulCLM_mul, (star_mul_self_eq_one_and_mul_star_self_eq_one ha').1, (star_mul_self_eq_one_and_mul_star_self_eq_one hb').1, leftRightMulCLM_one_one]
  have k := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ hu hv).2.2 e1
  have ra : ∀ u, star a' * a = u → a = a' * u := fun u hu' => by
    rw [← hu', ← mul_assoc, (star_mul_self_eq_one_and_mul_star_self_eq_one ha').2, one_mul]
  have rb : ∀ u, star b' * b = u → b = b' * u := fun u hu' => by
    rw [← hu', ← mul_assoc, (star_mul_self_eq_one_and_mul_star_self_eq_one hb').2, one_mul]
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · left; rw [ra _ k1, rb _ k2]; simp
  · right; rw [ra _ k1, rb _ k2]; simp

def constantMonoidElement (ε : ℝ) : SpinGaugeMonoid 2 2 := ((ε : ℍ), (ε : ℍ), (fun _ => (ε : ℍ), 1))

theorem constantMonoidElement_eq_diagonalGaugeElement (ε : ℝ) : constantMonoidElement ε = diagonalGaugeElement (ε : ℍ) (ε : ℍ) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  fin_cases i <;> rfl

theorem signAlgebraElement_mem_unitary (ε : ℝ) (hε : IsSign ε) :
    ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]
  rcases hε with rfl | rfl <;> simp [Prod.ext_iff, funext_iff]

theorem signAlgebraElement_eq_cen (ε : ℝ) (hε : IsSign ε) :
    ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) = centralElement ![ε, ε] ![((ε * ε : ℝ) : ℂ), ((ε * ε : ℝ) : ℂ)] := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hεε]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [centralElement]

theorem constantMonoidElement_mem_unitary (ε : ℝ) (hε : IsSign ε) : constantMonoidElement ε ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  rcases hε with rfl | rfl <;> simp [constantMonoidElement, Prod.ext_iff, funext_iff]

theorem constantMonoidElement_mul_comm (ε : ℝ) (k : SpinGaugeMonoid 2 2) : constantMonoidElement ε * k = k * constantMonoidElement ε := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · exact Quaternion.coe_commutes ε k.1
  · exact Quaternion.coe_commutes ε k.2.1
  · exact Quaternion.coe_commutes ε (k.2.2.1 i)
  · simp [constantMonoidElement]

theorem leftRightMulCLM_constantMonoidElement (ε : ℝ) (hε : IsSign ε) : leftRightMulCLM (constantMonoidElement ε).1 (constantMonoidElement ε).2.1 = 1 := by
  rcases hε with rfl | rfl
  · simpa [constantMonoidElement] using leftRightMulCLM_one_one
  · ext1 v
    simp only [constantMonoidElement, leftRightMulCLM_apply, Quaternion.coe_neg, Quaternion.coe_one, star_neg, star_one, neg_one_mul,
      mul_neg, mul_one, neg_neg, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.one_apply]

theorem isIneffectiveCentral_constantMonoidElement (ε : ℝ) (hε : IsSign ε) : bifundamentalDoubletFirstRep.IsIneffectiveCentral (constantMonoidElement ε) := by
  have hq : bifundamentalDoubletFirstRep.quaternionMul (ε : ℍ) * bifundamentalDoubletFirstRep.groupAction ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) = 1 := by
    rw [((Fact.out : SignTwistedActionKernels) ε hε).2.1 _ (signAlgebraElement_mem_unitary ε hε)]
    exact ⟨ε, ε, hε, hε, signAlgebraElement_eq_cen ε hε⟩
  exact ⟨constantMonoidElement_mem_unitary ε hε, constantMonoidElement_mul_comm ε, leftRightMulCLM_constantMonoidElement ε hε, hq, hq⟩

theorem isIneffectiveCentral_diagonalGaugeElement_of_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : bifundamentalDoubletFirstRep.IsIneffectiveCentral (diagonalGaugeElement (ε : ℍ) (ε : ℍ)) := by
  rw [← constantMonoidElement_eq_diagonalGaugeElement]; exact isIneffectiveCentral_constantMonoidElement ε hε

theorem jv_eT_eq_eT_mul_left (x : ℍ) : complexStructure (quaternionCoordIsometry x) = quaternionCoordIsometry (imaginaryUnits 0 * x) := by
  rw [complexStructure, leftRightMulCLM_quaternionCoordIsometry, star_one, mul_one]

def ScalesComplexStructure (O : RealFourSpace →L[ℝ] RealFourSpace) (c : ℝ) : Prop := ∀ v, O (complexStructure v) = c • complexStructure (O v)

theorem normalizesComplexStructure_iff_exists_sign (O : RealFourSpace →L[ℝ] RealFourSpace) : NormalizesComplexStructure O ↔ ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ScalesComplexStructure O c := by
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, fun v => by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, fun v => by rw [h, neg_one_smul]⟩
  · rintro ⟨c, rfl | rfl, h⟩
    · exact Or.inl fun v => by rw [h, one_smul]
    · exact Or.inr fun v => by rw [h, neg_one_smul]

theorem mul_i_eq_smul_i_mul_of_scalesComplexStructure {p q : ℍ} (hq : ‖q‖ = 1) {c : ℝ} (h : ScalesComplexStructure (leftRightMulCLM p q) c) :
    p * imaginaryUnits 0 = c • (imaginaryUnits 0 * p) := by
  have hqq := (star_mul_self_eq_one_and_mul_star_self_eq_one hq).2
  have := h (quaternionCoordIsometry q)
  rw [jv_eT_eq_eT_mul_left, leftRightMulCLM_quaternionCoordIsometry, leftRightMulCLM_quaternionCoordIsometry, jv_eT_eq_eT_mul_left, ← map_smul] at this
  have h2 := quaternionCoordIsometry.injective this
  have e1 : p * (imaginaryUnits 0 * q) * star q = p * imaginaryUnits 0 := by rw [mul_assoc, mul_assoc, hqq, mul_one]
  have e2 : imaginaryUnits 0 * (p * q * star q) = imaginaryUnits 0 * p := by rw [mul_assoc p, hqq, mul_one]
  rw [e1, e2] at h2
  exact h2

theorem imJ_eq_zero_and_imK_eq_zero_of_commute_i (p : ℍ) : p * imaginaryUnits 0 = (1 : ℝ) • (imaginaryUnits 0 * p) → p.imJ = 0 ∧ p.imK = 0 := by
  rw [Quaternion.ext_iff]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  intro h1 h2; constructor <;> linarith

theorem re_eq_zero_and_imI_eq_zero_of_anticommute_i (p : ℍ) : p * imaginaryUnits 0 = (-1 : ℝ) • (imaginaryUnits 0 * p) → p.re = 0 ∧ p.imI = 0 := by
  rw [Quaternion.ext_iff]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  intro h1 h2; constructor <;> linarith

theorem normalizesImagI_of_normalizesComplexStructure {p q : ℍ} (hq : ‖q‖ = 1) (h : NormalizesComplexStructure (leftRightMulCLM (star p) (star q))) : NormalizesImagI p := by
  have hq' : ‖star q‖ = 1 := by rw [norm_star, hq]
  obtain ⟨c, hc, hN⟩ := (normalizesComplexStructure_iff_exists_sign _).1 h
  have := mul_i_eq_smul_i_mul_of_scalesComplexStructure hq' hN
  have hs : NormalizesImagI (star p) := by
    rcases hc with rfl | rfl
    · exact Or.inl (imJ_eq_zero_and_imK_eq_zero_of_commute_i _ this)
    · exact Or.inr (re_eq_zero_and_imI_eq_zero_of_anticommute_i _ this)
  simpa [NormalizesImagI] using hs

end MonopoleEquations.QuasiChartPullback
