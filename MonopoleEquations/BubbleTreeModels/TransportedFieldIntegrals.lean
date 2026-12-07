import MonopoleEquations.BubbleTreeModels.SimilarityTransformations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set Module
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Fact LeftRightMulIsDoubleCover]

def leftRightMulIsometry {h : ℍ} (hh : ‖h‖ = 1) : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace :=
  { toLinearEquiv := LinearEquiv.ofLinear (leftRightMulCLM h 1 : RealFourSpace →ₗ[ℝ] RealFourSpace) (leftRightMulCLM (star h) 1 : RealFourSpace →ₗ[ℝ] RealFourSpace)
      (LinearMap.ext fun y => leftRightMulCLM_apply_star_apply hh y) (LinearMap.ext fun y => leftRightMulCLM_star_apply_apply hh y)
    norm_map' := norm_leftRightMulCLM_one_apply hh }

theorem leftRightMulIsometry_apply {h : ℍ} (hh : ‖h‖ = 1) (y : RealFourSpace) : leftRightMulIsometry hh y = leftRightMulCLM h 1 y := rfl

theorem similarityMap_eq_add_smul_leftRightMulIsometry {w : SimilarityData} (hw : IsSimilarity w) (y : RealFourSpace) : similarityMap w y = w.1 + w.2.1 • leftRightMulIsometry hw.2 y := rfl

theorem integral_comp_similarityMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : SimilarityData} (hw : IsSimilarity w)
    (f : RealFourSpace → F) : ∫ y, f (similarityMap w y) = (w.2.1 ^ 4)⁻¹ • ∫ y, f y := by
  simp_rw [similarityMap_eq_add_smul_leftRightMulIsometry hw]
  rw [(leftRightMulIsometry hw.2).measurePreserving.integral_comp (leftRightMulIsometry hw.2).toHomeomorph.measurableEmbedding
    (fun z => f (w.1 + w.2.1 • z))]
  rw [Measure.integral_comp_smul volume (fun z => f (w.1 + z)) w.2.1, integral_add_left_eq_self]
  simp [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hw.1 4)]

theorem integrable_comp_similarityMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : SimilarityData} (hw : IsSimilarity w)
    {f : RealFourSpace → F} (hf : Integrable f) : Integrable (fun y => f (similarityMap w y)) := by
  simp_rw [similarityMap_eq_add_smul_leftRightMulIsometry hw]
  have h1 : Integrable (fun z => f (w.1 + w.2.1 • z)) :=
    (hf.comp_add_left w.1).comp_smul hw.1.ne'
  exact ((leftRightMulIsometry hw.2).measurePreserving.integrable_comp_emb
    (leftRightMulIsometry hw.2).toHomeomorph.measurableEmbedding).2 h1

theorem inner_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (v v' : V) : ⟪P.groupAction g v, P.groupAction g v'⟫ = ⟪v, v'⟫ := by
  rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
    hP.groupAction_one]
  rfl

theorem norm_sq_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (v : V) : ‖P.groupAction g v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_groupAction_of_mem_unitary hP hg]

def transportedField (P : QuaternionicRepresentation r s V) (w : SimilarityData) (u : RealFourSpace → GaugeAmbientAlgebra r s) (ψ : RealFourSpace → V) : RealFourSpace → V :=
  fun y => w.2.1 ^ 2 • P.groupAction (u y) (ψ (similarityMap w y))

theorem integral_inner_transportedField {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {w : SimilarityData} (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s}
    (hu : IsSmoothUnitaryOn u univ) (ψ ψ' : RealFourSpace → V) :
    ∫ y, ⟪transportedField P w u ψ y, transportedField P w u ψ' y⟫ = ∫ y, ⟪ψ y, ψ' y⟫ := by
  have : ∀ y, ⟪transportedField P w u ψ y, transportedField P w u ψ' y⟫ = w.2.1 ^ 4 * ⟪ψ (similarityMap w y), ψ' (similarityMap w y)⟫ := by
    intro y
    simp only [transportedField, real_inner_smul_left, real_inner_smul_right, inner_groupAction_of_mem_unitary hP (hu.mem_unitary y (mem_univ y))]
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_comp_similarityMap hw (fun y => ⟪ψ y, ψ' y⟫), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hw.1 4).ne', one_mul]

theorem norm_sq_transportedField {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {w : SimilarityData} {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u univ)
    (ψ : RealFourSpace → V) (y : RealFourSpace) : ‖transportedField P w u ψ y‖ ^ 2 = w.2.1 ^ 4 * ‖ψ (similarityMap w y)‖ ^ 2 := by
  simp only [transportedField, norm_smul, mul_pow, norm_sq_groupAction_of_mem_unitary hP (hu.mem_unitary y (mem_univ y)), Real.norm_eq_abs, sq_abs]
  ring

theorem integrable_norm_sq_transportedField {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {w : SimilarityData} (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s}
    (hu : IsSmoothUnitaryOn u univ) {ψ : RealFourSpace → V} (hψ : Integrable fun y => ‖ψ y‖ ^ 2) :
    Integrable fun y => ‖transportedField P w u ψ y‖ ^ 2 := by
  simp_rw [norm_sq_transportedField hP hu]
  exact (integrable_comp_similarityMap hw hψ).const_mul _

theorem contDiff_transportedField {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (w : SimilarityData) {u : RealFourSpace → GaugeAmbientAlgebra r s}
    (hu : IsSmoothUnitaryOn u univ) {ψ : RealFourSpace → V} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (transportedField P w u ψ) :=
  ((hP.contDiff_groupAction.comp (contDiffOn_univ.1 hu.contDiffOn)).clm_apply (hψ.comp (contDiff_similarityMap w))).const_smul _

end TreeAutomorphismFiniteness
end MonopoleEquations
