import MonopoleEquations.NeckMetricEstimates.ComplexStructureSign
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureNormalizer
open LeftRightQuaternionMul QuaternionStarNorm

theorem complexStructure_quaternionCoordIsometry (x : ℍ) : complexStructure (quaternionCoordIsometry x) = quaternionCoordIsometry (imaginaryUnits 0 * x) := by
  rw [complexStructure, leftRightMulCLM_quaternionCoordIsometry, star_one, mul_one]

theorem mul_star_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]; simp

theorem commutesWithComplexStructureUpTo_leftRightMulCLM_iff (p q : ℍ) (hq : ‖q‖ = 1) (c : ℝ) :
    CommutesWithComplexStructureUpTo (leftRightMulCLM p q) c ↔ p * imaginaryUnits 0 = c • (imaginaryUnits 0 * p) := by
  have hqq := mul_star_eq_one_of_norm_eq_one hq
  constructor
  · intro h
    have := h (quaternionCoordIsometry q)
    rw [complexStructure_quaternionCoordIsometry, leftRightMulCLM_quaternionCoordIsometry, leftRightMulCLM_quaternionCoordIsometry, complexStructure_quaternionCoordIsometry, ← map_smul] at this
    have h2 := quaternionCoordIsometry.injective this
    have e1 : p * (imaginaryUnits 0 * q) * star q = p * imaginaryUnits 0 := by rw [mul_assoc, mul_assoc, hqq, mul_one]
    have e2 : imaginaryUnits 0 * (p * q * star q) = imaginaryUnits 0 * p := by rw [mul_assoc p, hqq, mul_one]
    rw [e1, e2] at h2
    exact h2
  · intro h v
    obtain ⟨x, rfl⟩ := quaternionCoordIsometry.surjective v
    rw [complexStructure_quaternionCoordIsometry, leftRightMulCLM_quaternionCoordIsometry, leftRightMulCLM_quaternionCoordIsometry, complexStructure_quaternionCoordIsometry, ← map_smul]
    congr 1
    rw [← mul_assoc p, h, smul_mul_assoc, smul_mul_assoc]
    congr 1
    simp only [mul_assoc]

theorem mul_imagI_eq_imagI_mul_iff (p : ℍ) : p * imaginaryUnits 0 = (1 : ℝ) • (imaginaryUnits 0 * p) ↔ p.imJ = 0 ∧ p.imK = 0 := by
  rw [Quaternion.ext_iff]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  constructor
  · intro h; constructor <;> linarith [h.1, h.2]
  · intro h; constructor <;> linarith [h.1, h.2]

theorem mul_imagI_eq_neg_imagI_mul_iff (p : ℍ) : p * imaginaryUnits 0 = (-1 : ℝ) • (imaginaryUnits 0 * p) ↔ p.re = 0 ∧ p.imI = 0 := by
  rw [Quaternion.ext_iff]
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  constructor
  · intro h; constructor <;> linarith [h.1, h.2]
  · intro h; constructor <;> linarith [h.1, h.2]

theorem normalizesComplexStructure_leftRightMulCLM_iff (p q : ℍ) (hq : ‖q‖ = 1) : NormalizesComplexStructure (leftRightMulCLM p q) ↔ NormalizesImagI p := by
  rw [normalizesComplexStructure_iff]
  constructor
  · rintro ⟨c, rfl | rfl, h⟩
    · exact Or.inl ((mul_imagI_eq_imagI_mul_iff p).1 ((commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq 1).1 h))
    · exact Or.inr ((mul_imagI_eq_neg_imagI_mul_iff p).1 ((commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq (-1)).1 h))
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, (commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq 1).2 ((mul_imagI_eq_imagI_mul_iff p).2 h)⟩
    · exact ⟨-1, Or.inr rfl, (commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq (-1)).2 ((mul_imagI_eq_neg_imagI_mul_iff p).2 h)⟩

theorem normalizesImagI_star_iff (p : ℍ) : NormalizesImagI p ↔ NormalizesImagI (star p) := by
  simp [NormalizesImagI]

theorem conjImagISign_eq_of_norm_eq_one (p : ℍ) (hp : ‖p‖ = 1) :
    (p.imJ = 0 ∧ p.imK = 0 → conjImagISign p = 1) ∧ (p.re = 0 ∧ p.imI = 0 → conjImagISign p = -1) := by
  have hn := quaternion_norm_sq_eq_coords p
  rw [hp] at hn
  constructor
  · rintro ⟨h1, h2⟩
    simp [conjImagISign, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, h1, h2]
    nlinarith
  · rintro ⟨h1, h2⟩
    simp [conjImagISign, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, h1, h2]
    nlinarith

theorem leftRightMulCLM_isOrientedOrthogonal_and_sign (p q : ℍ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    IsOrientedOrthogonalNormalizingIf (leftRightMulCLM p q) False ∧ (NormalizesComplexStructure (leftRightMulCLM p q) ↔ NormalizesImagI p) ∧
    (NormalizesImagI p ↔ NormalizesImagI (star p)) ∧ (NormalizesImagI p → complexStructureSign (leftRightMulCLM p q) = conjImagISign p ∧ conjImagISign (star p) = conjImagISign p) := by
  refine ⟨⟨norm_leftRightMulCLM_apply hp hq, by rw [det_leftRightMulCLM hp hq]; norm_num, False.elim⟩, normalizesComplexStructure_leftRightMulCLM_iff p q hq,
    normalizesImagI_star_iff p, fun h => ?_⟩
  have hs : ‖star p‖ = 1 := by rw [norm_star, hp]
  rcases h with h | h
  · have h' : (star p).imJ = 0 ∧ (star p).imK = 0 := by simp [h.1, h.2]
    rw [complexStructureSign_eq_of_isometry (norm_leftRightMulCLM_apply hp hq) ((commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq 1).2 ((mul_imagI_eq_imagI_mul_iff p).2 h)),
      (conjImagISign_eq_of_norm_eq_one p hp).1 h, (conjImagISign_eq_of_norm_eq_one _ hs).1 h']
    exact ⟨rfl, rfl⟩
  · have h' : (star p).re = 0 ∧ (star p).imI = 0 := by simp [h.1, h.2]
    rw [complexStructureSign_eq_of_isometry (norm_leftRightMulCLM_apply hp hq) ((commutesWithComplexStructureUpTo_leftRightMulCLM_iff p q hq (-1)).2 ((mul_imagI_eq_neg_imagI_mul_iff p).2 h)),
      (conjImagISign_eq_of_norm_eq_one p hp).2 h, (conjImagISign_eq_of_norm_eq_one _ hs).2 h']
    exact ⟨rfl, rfl⟩

def scalarElement (ε : ℝ) : SpinGaugeMonoid 2 2 := ((ε : ℍ), (ε : ℍ), (fun _ => (ε : ℍ), 1))

theorem signPair_mem_unitary (ε : ℝ) (hε : IsSign ε) :
    ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]
  rcases hε with rfl | rfl <;> simp [Prod.ext_iff, funext_iff]

theorem signPair_eq_centralElement (ε : ℝ) (hε : IsSign ε) :
    ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) = centralElement ![ε, ε] ![((ε * ε : ℝ) : ℂ), ((ε * ε : ℝ) : ℂ)] := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hεε]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [centralElement]

theorem scalarElement_mem_unitary (ε : ℝ) (hε : IsSign ε) : scalarElement ε ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  rcases hε with rfl | rfl <;> simp [scalarElement, Prod.ext_iff, funext_iff]

theorem scalarElement_mul_comm (ε : ℝ) (k : SpinGaugeMonoid 2 2) : scalarElement ε * k = k * scalarElement ε := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · exact Quaternion.coe_commutes ε k.1
  · exact Quaternion.coe_commutes ε k.2.1
  · exact Quaternion.coe_commutes ε (k.2.2.1 i)
  · simp [scalarElement]

theorem leftRightMulCLM_scalarElement (ε : ℝ) (hε : IsSign ε) : leftRightMulCLM (scalarElement ε).1 (scalarElement ε).2.1 = 1 := by
  rcases hε with rfl | rfl
  · simpa [scalarElement] using leftRightMulCLM_one_one
  · ext1 v
    simp only [scalarElement, leftRightMulCLM_apply, Quaternion.coe_neg, Quaternion.coe_one, star_neg, star_one, neg_one_mul,
      mul_neg, mul_one, neg_neg, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.one_apply]

theorem isIneffectiveCentral_firstRep_scalarElement (ε : ℝ) (hε : IsSign ε) : bifundamentalDoubletFirstRep.IsIneffectiveCentral (scalarElement ε) := by
  have hq : bifundamentalDoubletFirstRep.quaternionMul (ε : ℍ) * bifundamentalDoubletFirstRep.groupAction ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) = 1 := by
    rw [(signTwistedActionKernels ε hε).2.1 _ (signPair_mem_unitary ε hε)]
    exact ⟨ε, ε, hε, hε, signPair_eq_centralElement ε hε⟩
  exact ⟨scalarElement_mem_unitary ε hε, scalarElement_mul_comm ε, leftRightMulCLM_scalarElement ε hε, hq, hq⟩

theorem isIneffectiveCentral_secondRep_scalarElement (ε : ℝ) (hε : IsSign ε) : bifundamentalDoubletSecondRep.IsIneffectiveCentral (scalarElement ε) := by
  have hq : bifundamentalDoubletSecondRep.quaternionMul (ε : ℍ) * bifundamentalDoubletSecondRep.groupAction ((fun _ => (ε : ℍ), 1) : GaugeAmbientAlgebra 2 2) = 1 := by
    rw [(signTwistedActionKernels ε hε).2.2.1 _ (signPair_mem_unitary ε hε)]
    exact ⟨ε, ε, hε, hε, signPair_eq_centralElement ε hε⟩
  exact ⟨scalarElement_mem_unitary ε hε, scalarElement_mul_comm ε, leftRightMulCLM_scalarElement ε hε, hq, hq⟩

theorem scalarElement_one : scalarElement 1 = 1 := by
  simp [scalarElement, Prod.ext_iff, funext_iff]

theorem scalarElement_neg_one : scalarElement (-1) = diagonalGaugeElement (-1) (-1) := by
  simp [scalarElement, diagonalGaugeElement, Prod.ext_iff, funext_iff, Fin.forall_fin_two]

theorem isIneffectiveCentral_one_and_neg_one : bifundamentalDoubletFirstRep.IsIneffectiveCentral 1 ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1)) ∧ bifundamentalDoubletSecondRep.IsIneffectiveCentral 1 ∧ bifundamentalDoubletSecondRep.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1)) := by
  have h1 : IsSign 1 := Or.inl rfl
  have h2 : IsSign (-1) := Or.inr rfl
  rw [← scalarElement_one, ← scalarElement_neg_one]
  exact ⟨isIneffectiveCentral_firstRep_scalarElement 1 h1, isIneffectiveCentral_firstRep_scalarElement (-1) h2, isIneffectiveCentral_secondRep_scalarElement 1 h1, isIneffectiveCentral_secondRep_scalarElement (-1) h2⟩

end ComplexStructureNormalizer
end MonopoleEquations
