import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasis
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignAdmissibleProjection
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignGroupAction
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationSignLocallyConstant
open scoped Topology
noncomputable section
namespace MonopoleEquations
open ContinuousLinearMap KernelComplementBasis OrientationSignContinuity

theorem constantReferenceSignProperties_holds [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus]
    [Fact OrbitDirectionsEquivariant] : ConstantReferenceSignProperties := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV r S t x hz _ hS hc
  have OT := (Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV
  have hlap := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  have hDd := (OT.2.2.2.2 t x hz.1).1 hz.2
  refine ⟨index_eq_of_isFiniteRankLimit_prod_zero_sub hS hc (hV.isFiniteIndex_deformationOperator t x hz.1), fun v hv => ⟨exists_isAdmissibleProjection hlap hv,
    fun P h1 h2 => isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS hc P ⟨h1, h2⟩, ?_,
    fun A η hA => orientationSign_comp_add_infinitesimalAction 𝒢 hlap hDd hv hS hc A η hA, fun g => orientationSign_action_eq 𝒢 hV hz hv hS hc g,
    eventually_orientationSign_eq 𝒢 hV hz hv hS hc⟩⟩
  intro S' hS' hcS'
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv
  have hc' : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S') := by
    have e : (𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S' =
        ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S) - (S' - S) := by abel
    rw [e]; exact isFiniteRankLimit_sub hc hcS'
  obtain ⟨hi, h1⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS hc P hP
  obtain ⟨_, h2⟩ := isInvertible_prod_and_orientationSign_eq_relativeSign 𝒢 hlap hDd hv hS' hc' P hP
  rw [h1, h2]
  have RA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)
  have hSS' : IsFiniteRankLimit (S - S') := by
    have := isFiniteRankLimit_neg hcS'; rwa [neg_sub] at this
  exact (RA.2.1 S' S _ hS' hS hi hSS' (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc' P)).1

instance instFactConstantReferenceSignProperties
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus] [Fact OrbitDirectionsEquivariant] :
    Fact ConstantReferenceSignProperties := ⟨constantReferenceSignProperties_holds⟩

end MonopoleEquations
