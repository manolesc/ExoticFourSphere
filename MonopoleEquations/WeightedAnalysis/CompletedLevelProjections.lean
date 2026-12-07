import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CompletedGaugeAlgebraEvaluation

def limitPartLinear (D : CouplingPath) (z : ℂ) : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace →ₗ[ℝ] ModelFibreAlgebra where
  toFun a := a.fst • fibreOne + diskCutoff z • D.fibreAlgebraAngularTransport a.snd.1 z
  map_add' a b := by
    simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add, add_smul, fibreAlgebraAngularTransport, map_add, smul_add]
    abel
  map_smul' c a := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul, fibreAlgebraAngularTransport,
      map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm (diskCutoff z) c]

def limitPartCLM (D : CouplingPath) (z : ℂ) : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace →L[ℝ] ModelFibreAlgebra := (limitPartLinear D z).toContinuousLinearMap

def fstCLM (D : CouplingPath) : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace →L[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ D.fibreAlgebraLimitSubspace ∘ₗ (WithLp.linearEquiv 2 ℝ (ℝ × D.fibreAlgebraLimitSubspace)).toLinearMap).toContinuousLinearMap

theorem firstCoord_apply (D : CouplingPath) (a : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) : fstCLM D a = a.fst := rfl

theorem fibreAlgebraFunction_eq_add {D : CouplingPath} (g : D.FibreAlgebraSectionSpace) (z : ℂ) : fibreAlgebraFunction g z = limitPartCLM D z g.1 + connectionWeight z • g.2.1 z := rfl

section
variable {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (m : ℕ)

def limitProjection : 𝒮.algebraScale.CompletedLevel m →L[ℝ] OrthogonalSum ℝ D.fibreAlgebraLimitSubspace :=
  (LinearMap.fst ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule fibreNegationSymmetry)).extendOfNorm (𝒮.algebraScale.toCompletedLevel m)
def sectionProjection : 𝒮.algebraScale.CompletedLevel m →L[ℝ] s.CompletedLevel m :=
  ((s.toCompletedLevel m).comp (LinearMap.snd ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule fibreNegationSymmetry))).extendOfNorm (𝒮.algebraScale.toCompletedLevel m)

theorem algebraScale_inner_self_eq (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s) (k : ℕ) (g : D.FibreAlgebraSectionSpace) :
    𝒮.algebraScale.innerForm k g g = ‖g.1‖ ^ 2 + s.innerForm k g.2 g.2 := by
  rw [hσ]
  simp [InnerProductScale.orthogonalProd, InnerProductScale.ofInnerProductSpace]

theorem algebraScale_levelNorm_sq (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s) (k : ℕ) (g : D.FibreAlgebraSectionSpace) :
    𝒮.algebraScale.levelNorm k g ^ 2 = ‖g.1‖ ^ 2 + s.levelNorm k g.2 ^ 2 := by
  have h0 : 0 ≤ s.innerForm k g.2 g.2 := (s.inner_zero_self_nonneg _).trans (s.inner_zero_le k _)
  have h1 : 0 ≤ 𝒮.algebraScale.innerForm k g g := (𝒮.algebraScale.inner_zero_self_nonneg _).trans (𝒮.algebraScale.inner_zero_le k _)
  unfold InnerProductScale.levelNorm
  rw [Real.sq_sqrt h1, Real.sq_sqrt h0, algebraScale_inner_self_eq 𝒮 s hσ]

variable [Fact ContinuousExtensionProperties]

theorem norm_algebraScale_toCompletedLevel (k : ℕ) (g : D.FibreAlgebraSectionSpace) : ‖𝒮.algebraScale.toCompletedLevel k g‖ = 𝒮.algebraScale.levelNorm k g :=
  ((Fact.out : ContinuousExtensionProperties) D.FibreAlgebraSectionSpace 𝒮.algebraScale D.FibreAlgebraSectionSpace 𝒮.algebraScale k k).1 g
theorem denseRange_toCompletedLevel (k : ℕ) : DenseRange (𝒮.algebraScale.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) D.FibreAlgebraSectionSpace 𝒮.algebraScale D.FibreAlgebraSectionSpace 𝒮.algebraScale k k).2.2.1
theorem norm_sectionScale_toCompletedLevel (k : ℕ) (u : rapidEquivariantSubmodule fibreNegationSymmetry) : ‖s.toCompletedLevel k u‖ = s.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule fibreNegationSymmetry) s (rapidEquivariantSubmodule fibreNegationSymmetry) s k k).1 u

variable {s} (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s)
include hσ

theorem norm_fst_le_norm_toCompletedLevel (g : D.FibreAlgebraSectionSpace) : ‖g.1‖ ≤ 1 * ‖𝒮.algebraScale.toCompletedLevel m g‖ := by
  have h0 : 0 ≤ s.innerForm m g.2 g.2 := (s.inner_zero_self_nonneg _).trans (s.inner_zero_le m _)
  rw [one_mul, norm_algebraScale_toCompletedLevel]
  unfold InnerProductScale.levelNorm
  calc ‖g.1‖ = √(‖g.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by rw [algebraScale_inner_self_eq 𝒮 s hσ]; linarith)

theorem norm_snd_le_norm_toCompletedLevel (g : D.FibreAlgebraSectionSpace) : ‖s.toCompletedLevel m g.2‖ ≤ 1 * ‖𝒮.algebraScale.toCompletedLevel m g‖ := by
  rw [one_mul, norm_algebraScale_toCompletedLevel, norm_sectionScale_toCompletedLevel]
  unfold InnerProductScale.levelNorm
  exact Real.sqrt_le_sqrt (by rw [algebraScale_inner_self_eq 𝒮 s hσ]; nlinarith [sq_nonneg ‖g.1‖])

theorem limitProjection_toCompletedLevel (g : D.FibreAlgebraSectionSpace) : limitProjection 𝒮 m (𝒮.algebraScale.toCompletedLevel m g) = g.1 :=
  LinearMap.extendOfNorm_eq (denseRange_toCompletedLevel 𝒮 m) ⟨1, norm_fst_le_norm_toCompletedLevel 𝒮 m hσ⟩ g
theorem sectionProjection_toCompletedLevel (g : D.FibreAlgebraSectionSpace) : sectionProjection 𝒮 s m (𝒮.algebraScale.toCompletedLevel m g) = s.toCompletedLevel m g.2 :=
  LinearMap.extendOfNorm_eq (denseRange_toCompletedLevel 𝒮 m) ⟨1, norm_snd_le_norm_toCompletedLevel 𝒮 m hσ⟩ g
theorem norm_limitProjection_le_one : ‖limitProjection 𝒮 m‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le (denseRange_toCompletedLevel 𝒮 m) zero_le_one (norm_fst_le_norm_toCompletedLevel 𝒮 m hσ)
theorem norm_sectionProjection_le_one : ‖sectionProjection 𝒮 s m‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le (denseRange_toCompletedLevel 𝒮 m) zero_le_one (norm_snd_le_norm_toCompletedLevel 𝒮 m hσ)

theorem norm_sq_eq_norm_sq_limitProjection_add_sectionProjection (x : 𝒮.algebraScale.CompletedLevel m) : ‖x‖ ^ 2 = ‖limitProjection 𝒮 m x‖ ^ 2 + ‖sectionProjection 𝒮 s m x‖ ^ 2 := by
  refine (denseRange_toCompletedLevel 𝒮 m).induction_on (p := fun x => ‖x‖ ^ 2 = ‖limitProjection 𝒮 m x‖ ^ 2 + ‖sectionProjection 𝒮 s m x‖ ^ 2) x
    (isClosed_eq (continuous_norm.pow 2)
      (((limitProjection 𝒮 m).continuous.norm.pow 2).add ((sectionProjection 𝒮 s m).continuous.norm.pow 2))) (fun g => ?_)
  have h1 := limitProjection_toCompletedLevel 𝒮 m hσ g
  have h2 := sectionProjection_toCompletedLevel 𝒮 m hσ g
  have h3 := norm_algebraScale_toCompletedLevel 𝒮 m g
  have h4 := norm_sectionScale_toCompletedLevel s m g.2
  have h5 := algebraScale_levelNorm_sq 𝒮 s hσ m g
  simp only [h1, h2, h3, h4, h5]
end

end CompletedGaugeAlgebraEvaluation
end MonopoleEquations
