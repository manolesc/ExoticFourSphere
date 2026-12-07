import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorSmoothCoefficients
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorPerturbation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorSmoothPath
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorSymbol
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def positiveProductCLM (P : QuaternionicRepresentation r s V) : ConfigurationFibre r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => P.deformationOperatorPerturbation u.fst
      map_add' := fun u u' => by ext1 w; exact deformationOperatorPerturbation_add_left P u.fst u'.fst w
      map_smul' := fun c u => by ext1 w; exact deformationOperatorPerturbation_smul_left P c u.fst w }
def negativeProductCLM (P : QuaternionicRepresentation r s V) : ConfigurationFibre r s V →L[ℝ] DeformationTargetFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => P.adjointOperatorPerturbation u.fst
      map_add' := fun u u' => by ext1 w; exact adjointOperatorPerturbation_add_left P u.fst u'.fst w
      map_smul' := fun c u => by ext1 w; exact adjointOperatorPerturbation_smul_left P c u.fst w }
theorem positiveProductCLM_apply (P : QuaternionicRepresentation r s V) (u : ConfigurationFibre r s V) (w : DeformationDomainFiber r s V) : positiveProductCLM P u w = P.deformationOperatorPerturbation u.fst w := rfl
theorem negativeProductCLM_apply (P : QuaternionicRepresentation r s V) (u : ConfigurationFibre r s V) (w : DeformationTargetFiber r s V) : negativeProductCLM P u w = P.adjointOperatorPerturbation u.fst w := rfl
end DeformationOperatorSymbol
open DeformationOperatorSymbol

theorem exists_deformationOperators [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds] [Fact BundleCocyclesOrthogonal] [Fact DeformationOperatorGlobalProperties] :
    ExistsDeformationOperators := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟
  have hG := fun t => (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (𝒟.metric t) hP
  obtain ⟨hWp, hneg, -, hcpm, -, -, hXi, -, -⟩ := hG 0
  have hX := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).1
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (𝒜.chart a).open_target
  have he : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒟.metric z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric
  have hinv : ∀ a t, ∀ x ∈ 𝒜.chartTarget a, ((𝒟.metric t).frame a x).IsInvertible := fun a t => ((𝒟.metric t).frame_isSmoothOn a).isInvertible
  have hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒟.referencePotential z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.contDiffOn_referencePotential
  have hpot := fun t => (hG t).2.2.2.2.2.2.2.2 (𝒟.referencePotential t) (𝒟.isConnection_referencePotential t)
  obtain ⟨Dp0, hDp0, hDpP⟩ := exists_isSmoothFirstOrderPath hWp hneg (fun t a x => positiveOperatorSymbol P ((𝒟.metric t).frame a) x)
    (fun t a x => positiveOperatorConnectionTerm P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_positiveOperatorSymbol (e := fun t => (𝒟.metric t).frame a) (he a) P)
    (fun a => contDiffOn_positiveOperatorConnectionTerm (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a) P)
    (fun t v => (𝒟.metric t).localDeformationOperator (𝒟.referencePotential t) v)
    (fun t u a x hx => deformationOperator_eq_firstOrderOp P _ _ _ x (differentiableAt_smoothSections u a x hx))
    (fun t u => (hpot t).2.2.1 u.1 u.2.1)
  obtain ⟨Dm0, hDm0, hDmP⟩ := exists_isSmoothFirstOrderPath hneg hWp (fun t a x => negativeOperatorSymbol P ((𝒟.metric t).frame a) x)
    (fun t a x => negativeOperatorConnectionTerm P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_negativeOperatorSymbol (e := fun t => (𝒟.metric t).frame a) (he a) P)
    (fun a => contDiffOn_negativeOperatorConnectionTerm (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a) P)
    (fun t v => (𝒟.metric t).localDeformationAdjoint (𝒟.referencePotential t) v)
    (fun t u a x hx => adjointChiralCodiffOperator_eq_firstOrderOp P _ _ _ x (differentiableAt_smoothSections u a x hx))
    (fun t u => (hpot t).2.2.2.1 u.1 u.2.1)
  have hα : ∀ u : B.configCocycle.smoothSections, B.cotangentAdjointCocycle.IsSmoothSection fun a x => (u.1 a x).fst := fun u => ((hXi u.1).1 u.2.1).1
  obtain ⟨βp, hβp, hβpA⟩ := exists_isTameBilinear hX hWp hneg (positiveProductCLM P) (fun u v => (hcpm _ (hα u)).1 v.1 v.2.1)
  obtain ⟨βm, hβm, hβmA⟩ := exists_isTameBilinear hX hneg hWp (negativeProductCLM P) (fun u v => (hcpm _ (hα u)).2 v.1 v.2.1)
  refine ⟨hWp, hneg, ⟨Dp0, βp⟩, ⟨Dm0, βm⟩, ⟨?_, ?_, fun u v a x hx => hβp u v a x hx,
    fun u v a x hx => hβm u v a x hx⟩, fun σX σ σ' hσX hσ hσ' =>
      ⟨⟨hDpP σ σ' hσ hσ', hβpA σX σ σ' hσX hσ hσ'⟩, ⟨hDmP σ' σ hσ' hσ, hβmA σX σ' σ hσX hσ' hσ⟩⟩⟩
  · intro t u v a x hx
    have h1 := deformationOperator_add_potential P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (fun x => (u.1 a x).fst) (v.1 a) x
    show (Dp0 t v + βp u v).1 a x = _
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hDp0 t v a hx, hβp u v a x hx, positiveProductCLM_apply]
    exact h1.symm
  · intro t u v a x hx
    have h1 := adjointChiralCodiffOperator_add_potential P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (fun x => (u.1 a x).fst) (v.1 a) x
    show (Dm0 t v + βm u v).1 a x = _
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hDm0 t v a hx, hβm u v a x hx, negativeProductCLM_apply]
    exact h1.symm

instance instFactDeformationOperatorsExist [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator]
    [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds] [Fact BundleCocyclesOrthogonal] [Fact DeformationOperatorGlobalProperties] : Fact ExistsDeformationOperators :=
  ⟨exists_deformationOperators⟩

end MonopoleEquations
