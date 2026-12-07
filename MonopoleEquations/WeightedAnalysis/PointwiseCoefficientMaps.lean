import MonopoleEquations.WeightedAnalysis.EquationCoefficientFibreAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem star_real_smul (c : ℝ) (x : GaugeAmbientAlgebra 2 2) : star (c • x) = c • star x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [Quaternion.star_smul]
  · simp

@[simp] theorem cotangentTensor_toLp_apply (f : Fin 4 → ModelFibreAlgebra) (i : Fin 4) : (WithLp.toLp 2 f : CotangentTensor ModelFibreAlgebra) i = f i := rfl

def pointwiseContraction (a : GaugeFactor 2 2 → ℝ) (p : ModelFibreAlgebra × ℝ) (τ : FibreTensorSpace) : FieldSpace :=
  mkField (fun i => -InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ.fst i).gaugePart * star p.1.gaugePart))) (p.2 • τ.snd)

def pointwiseRightMul (a : GaugeFactor 2 2 → ℝ) (w : ModelFibreAlgebra) (u : FieldSpace) : FibreTensorSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 fun i => w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (u.fst i))), -(w.positivePart u.snd))

def pointwiseLeftMul (a : GaugeFactor 2 2 → ℝ) (p : ModelFibreAlgebra × ℝ) (u : FieldSpace) : FibreTensorSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 fun i => (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale a (u.fst i))).mul p.1, -(p.2 • u.snd))

theorem exists_continuousLinear_pointwiseContraction (a : GaugeFactor 2 2 → ℝ) : ∃ L : (ModelFibreAlgebra × ℝ) →L[ℝ] FibreTensorSpace →L[ℝ] FieldSpace, ∀ p τ, L p τ = pointwiseContraction a p τ := by
  refine exists_continuousBilinearMap_eq (pointwiseContraction a) (fun p p' τ => ?_) (fun c p τ => ?_) (fun p τ τ' => ?_) (fun c p τ => ?_)
  · refine fieldSpace_ext (fun i => ?_) ?_
    · simp [pointwiseContraction, gaugePart_add, star_add, mul_add, neg_add]; try abel
    · simp [pointwiseContraction, add_smul]; try abel
  · refine fieldSpace_ext (fun i => ?_) ?_
    · simp [pointwiseContraction, gaugePart_smul, star_real_smul, mul_smul_comm]
    · simp [pointwiseContraction, mul_smul]; try abel
  · refine fieldSpace_ext (fun i => ?_) ?_
    · simp [pointwiseContraction, gaugePart_add, add_mul, neg_add]; try abel
    · simp [pointwiseContraction]; try abel
  · refine fieldSpace_ext (fun i => ?_) ?_
    · simp [pointwiseContraction, gaugePart_smul, smul_mul_assoc]; try abel
    · simp [pointwiseContraction, smul_comm c]; try abel

theorem exists_continuousLinear_pointwiseRightMul (a : GaugeFactor 2 2 → ℝ) : ∃ L : ModelFibreAlgebra →L[ℝ] FieldSpace →L[ℝ] FibreTensorSpace, ∀ w u, L w u = pointwiseRightMul a w u := by
  refine exists_continuousBilinearMap_eq (pointwiseRightMul a) (fun p p' τ => ?_) (fun c p τ => ?_) (fun p τ τ' => ?_) (fun c p τ => ?_)
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseRightMul, fibreAlgebra_add_mul]; try abel
    · simp [pointwiseRightMul, positivePart_add_apply, neg_add]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseRightMul, fibreAlgebra_smul_mul]; try abel
    · simp [pointwiseRightMul, positivePart_smul_apply]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseRightMul, infinitesimalToFibreAlgebra_add, fibreAlgebra_mul_add]; try abel
    · simp [pointwiseRightMul, neg_add]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseRightMul, infinitesimalToFibreAlgebra_smul, fibreAlgebra_mul_smul]; try abel
    · simp [pointwiseRightMul]; try abel

theorem exists_continuousLinear_pointwiseLeftMul (a : GaugeFactor 2 2 → ℝ) : ∃ L : (ModelFibreAlgebra × ℝ) →L[ℝ] FieldSpace →L[ℝ] FibreTensorSpace, ∀ p u, L p u = pointwiseLeftMul a p u := by
  refine exists_continuousBilinearMap_eq (pointwiseLeftMul a) (fun p p' τ => ?_) (fun c p τ => ?_) (fun p τ τ' => ?_) (fun c p τ => ?_)
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseLeftMul, fibreAlgebra_mul_add]; try abel
    · simp [pointwiseLeftMul, add_smul, neg_add]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseLeftMul, fibreAlgebra_mul_smul]; try abel
    · simp [pointwiseLeftMul, mul_smul]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseLeftMul, infinitesimalToFibreAlgebra_add, fibreAlgebra_add_mul]; try abel
    · simp [pointwiseLeftMul, neg_add]; try abel
  · refine fibreTensorSpace_ext (fun i => ?_) ?_
    · simp [pointwiseLeftMul, infinitesimalToFibreAlgebra_smul, fibreAlgebra_smul_mul]; try abel
    · simp [pointwiseLeftMul, smul_comm c]; try abel

variable [Fact FieldComponentProperties]
theorem pointwiseContraction_negationSymmetry (a : GaugeFactor 2 2 → ℝ) (w : ModelFibreAlgebra) (c : ℝ) (τ : FibreTensorSpace) : pointwiseContraction a (fibreNegationSymmetry w, c) (fibreTensorNegationSymmetry τ) = fieldNegationSymmetry (pointwiseContraction a (w, c) τ) := by
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [fieldNegationSymmetry_fst]
    simp only [pointwiseContraction, mkField_fst_apply]
    rw [fibreTensorNegationSymmetry_fst, gaugePart_smul, smul_mul_assoc, map_smul, ofGaugeAlgebra_mul_star_fibreNegationSymmetry, map_smul, couplingScale_gaugeNegationSymmetry, map_neg, smul_neg]
  · rw [fieldNegationSymmetry_snd]
    simp only [pointwiseContraction, mkField_snd]
    rw [fibreTensorNegationSymmetry_snd, map_smul]

theorem pointwiseRightMul_negationSymmetry (a : GaugeFactor 2 2 → ℝ) (w : ModelFibreAlgebra) (u : FieldSpace) : pointwiseRightMul a (fibreNegationSymmetry w) (fieldNegationSymmetry u) = fibreTensorNegationSymmetry (pointwiseRightMul a w u) := by
  refine fibreTensorSpace_ext (fun i => ?_) ?_
  · rw [fibreTensorNegationSymmetry_fst]
    simp only [pointwiseRightMul, orthogonalSum_toLp_fst, cotangentTensor_toLp_apply]
    rw [fieldNegationSymmetry_fst, map_smul, infinitesimalToFibreAlgebra_smul, fibreAlgebra_mul_smul, couplingScale_gaugeNegationSymmetry, fibreNegationSymmetry_mul, fibreNegationSymmetry_infinitesimalToFibreAlgebra]
  · rw [fibreTensorNegationSymmetry_snd]
    simp only [pointwiseRightMul, orthogonalSum_toLp_snd]
    rw [fieldNegationSymmetry_snd, positivePart_fibreNegationSymmetry, map_neg]

theorem pointwiseLeftMul_negationSymmetry (a : GaugeFactor 2 2 → ℝ) (w : ModelFibreAlgebra) (c : ℝ) (u : FieldSpace) : pointwiseLeftMul a (fibreNegationSymmetry w, c) (fieldNegationSymmetry u) = fibreTensorNegationSymmetry (pointwiseLeftMul a (w, c) u) := by
  refine fibreTensorSpace_ext (fun i => ?_) ?_
  · rw [fibreTensorNegationSymmetry_fst]
    simp only [pointwiseLeftMul, orthogonalSum_toLp_fst, cotangentTensor_toLp_apply]
    rw [fieldNegationSymmetry_fst, map_smul, infinitesimalToFibreAlgebra_smul, fibreAlgebra_smul_mul, couplingScale_gaugeNegationSymmetry, fibreNegationSymmetry_mul, fibreNegationSymmetry_infinitesimalToFibreAlgebra]
  · rw [fibreTensorNegationSymmetry_snd]
    simp only [pointwiseLeftMul, orthogonalSum_toLp_snd]
    rw [fieldNegationSymmetry_snd, map_neg, map_smul]

end MonopoleEquations.EquationCoefficientMaps
