import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.WeightedAnalysis.ScaleProductEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace ScaleProductEstimates

theorem firstOrderRep_covariantDeriv_comp_inr (D : CouplingPath) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) (γ : Fin 2 → ModelFibreAlgebra →L[ℝ] FibreTensorSpace)
    (B : ℝ → ℂ → ModelFibreAlgebra →L[ℝ] FibreTensorSpace)
    (hL1 : ∀ s (u : ℂ → ModelFibreAlgebra), ∀ z ∈ originComplement, DifferentiableAt ℝ u z →
      D.gaugeCovariantDerivative s 0 (fun x => connectionWeight x • u x) z = slowWeight z • firstOrderOperator γ (B s) u z) (t : ℝ) :
    WeightedPuncturedPlane.RepresentsFirstOrderOperator (𝒮.covariantDeriv t ∘ₗ LinearMap.inr ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule ModelDeformationComplex.fibreNegationSymmetry)) γ (B t) := by
  intro u z hz
  simp only [LinearMap.comp_apply, LinearMap.inr_apply]
  rw [h𝒮.covariantDerivative_apply t (0, u) z hz]
  have hfn : fibreAlgebraFunction ((0, u) : D.FibreAlgebraSectionSpace) = fun x => connectionWeight x • u.1 x := by
    funext x; simp [fibreAlgebraFunction, scalarPart, limitValue, ModelDeformationComplex.CouplingPath.fibreAlgebraAngularTransport]
  have hc : scalarPart ((0, u) : D.FibreAlgebraSectionSpace) = 0 := by simp [scalarPart]
  rw [hfn, hc]
  have hd : DifferentiableAt ℝ u.1 z :=
    ((u.2.1 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  exact hL1 t u.1 z hz hd

end ScaleProductEstimates

set_option maxHeartbeats 1600000 in
open ScaleProductEstimates in
theorem covariantDeriv_elliptic_regularity [Fact CovariantDerivExplicitForm] [Fact StandardScaleElliptic] [Fact OperatorsSmoothInParameter] [Fact SplittingExtendsToCompletedLevel] [Fact ScaledDerivBoundedCalculus]
    [Fact ContinuousExtensionProperties] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] : CovariantDerivEllipticRegularity := by
  intro D hD 𝒮 h𝒮
  obtain ⟨s, hs, hσ⟩ := h𝒮.exists_algebraScale_eq_prod
  have hN : CovariantDerivExplicitForm := Fact.out
  have hN2 := hN D hD
  clear hN
  rcases hN2 with ⟨γ, γs, B, hN⟩
  have hBt := hN.1
  have hcc := hN.2.2.2.1
  have hL1 := hN.2.2.2.2.2.2.2.1
  have hTC : ScaledDerivBoundedCalculus := Fact.out
  have h12 := (hTC (ModelFibreAlgebra →L[ℝ] FibreTensorSpace) ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1
  have hTame : ∀ t, IsScaledDerivBounded 0 (B t) := (h12 0 B hBt).1
  have hrep := firstOrderRep_covariantDeriv_comp_inr D 𝒮 h𝒮 γ B (fun s u z hz hd => (hL1 s u z hz hd).2)
  have hSE : StandardScaleElliptic := Fact.out
  have hell := fun t => (hSE ModelFibreAlgebra ModelDeformationComplex.fibreNegationSymmetry s hs FibreTensorSpace ModelDeformationComplex.fibreTensorNegationSymmetry 𝒮.formScale h𝒮.formScale_isStandard).2 _ γ (B t) (hrep t)
    (hTame t) (hcc t).1 (hcc t).2
  have hMP : OperatorsSmoothInParameter := Fact.out
  have hpath := (hMP D hD 𝒮 h𝒮).2.2.1
  have hPS : ProdScaleLaws := Fact.out
  have hsp := orthogonalSplitting_of_eq_prod hPS s _ hσ
  refine ⟨fun t k => ?_, fun t k x y hxy => ?_⟩
  · obtain ⟨C, hC⟩ := (hell t).1 k
    exact exists_levelNorm_succ_le_of_eq_prod Fact.out hPS Fact.out s 𝒮.formScale _ hσ (𝒮.covariantDeriv t) k C hC
  · exact regularity_prod_of_regularity_snd Fact.out Fact.out Fact.out s 𝒮.formScale _ hsp (𝒮.covariantDeriv t) k ((hpath k).1 t)
      ((hell t).2.1 k) x y hxy

instance instFactCovariantDerivEllipticRegularity
    [Fact CovariantDerivExplicitForm] [Fact StandardScaleElliptic] [Fact OperatorsSmoothInParameter] [Fact SplittingExtendsToCompletedLevel] [Fact ScaledDerivBoundedCalculus]
    [Fact ContinuousExtensionProperties] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] : Fact CovariantDerivEllipticRegularity := ⟨covariantDeriv_elliptic_regularity⟩

end MonopoleEquations
