import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquationSpaceAction
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep

def equationActionCLM : ModelFibreAlgebra →L[ℝ] EquationSpace →L[ℝ] EquationSpace := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.1.choose
theorem fibreEquationAction_apply (w : ModelFibreAlgebra) (y : EquationSpace) : equationActionCLM w y = w.actOnEquation y :=
  (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.1.choose_spec w y
def ofGaugeAlgebraCLM : GaugeAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose
theorem gaugeAlgebraEmbedding_apply (ξ : GaugeAlgebra) : ofGaugeAlgebraCLM ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose_spec ξ
theorem fibreAlgebra_mk_ad (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.1
theorem fibreAlgebra_mk_m (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.2.2

def gaugeAlgebraEquationAction : GaugeAlgebra →L[ℝ] EquationSpace →L[ℝ] EquationSpace := equationActionCLM ∘L ofGaugeAlgebraCLM

theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v := by
  have ha : u.fst = v.fst := PiLp.ext h1
  exact (WithLp.ext_iff 2).2 (Prod.ext ha h2)

theorem gaugeAlgebraEquationAction_apply (hF : FieldComponentProperties) (ξ : GaugeAlgebra) (y : EquationSpace) : gaugeAlgebraEquationAction ξ y = equationRep ξ y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h37, -⟩ := hF
  have e : gaugeAlgebraEquationAction ξ y = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).actOnEquation y := by
    rw [gaugeAlgebraEquationAction, ContinuousLinearMap.comp_apply, fibreEquationAction_apply, gaugeAlgebraEmbedding_apply]
  rw [e]
  apply equationSpace_ext
  · intro k
    rw [(h37 _ y).1 k]
    simp only [QuaternionicRepresentation.infinitesimalToFibreAlgebra, fibreAlgebra_mk_ad]
    rfl
  · rw [(h37 _ y).2]
    simp only [QuaternionicRepresentation.infinitesimalToFibreAlgebra, fibreAlgebra_mk_m]
    rfl

theorem gaugeAlgebraEquationAction_equivariant (hF : FieldComponentProperties) (ξ : GaugeAlgebra) (y : EquationSpace) : gaugeAlgebraEquationAction (gaugeNegationSymmetry ξ) (equationNegationSymmetry y) = equationNegationSymmetry (gaugeAlgebraEquationAction ξ y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h33, h34, -, -, -, -⟩ := hF
  rw [gaugeAlgebraEquationAction, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fibreEquationAction_apply, fibreEquationAction_apply, gaugeAlgebraEmbedding_apply, gaugeAlgebraEmbedding_apply,
    ← h33]
  exact (h34 _).2.2.2.1 y

theorem equationRep_fst (ξ : GaugeAlgebra) (y : EquationSpace) (k : Fin 3) : (equationRep ξ y).fst k = InfinitesimalGaugeAlgebra.bracket ξ (y.fst k) := rfl
theorem equationRep_snd (ξ : GaugeAlgebra) (y : EquationSpace) : (equationRep ξ y).snd = infinitesimalRepresentation ξ y.snd := rfl
theorem equationNormalization_fst_zero (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).fst 0 = D.fiberConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (y.fst 0) := rfl
theorem equationNormalization_fst_one (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).fst 1 = D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (y.fst 1) := rfl
theorem equationNormalization_fst_two (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).fst 2 = D.fiberConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (y.fst 2) := rfl
theorem equationNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).snd = D.spinorDualWeight s z • y.snd := rfl

theorem equationNormalization_gaugeAlgebraEquationAction_comm (hF : FieldComponentProperties) (D : CouplingPath) (s : ℝ) (z : ℂ) (ξ : GaugeAlgebra) (y : EquationSpace) :
    D.equationNormalization s z (gaugeAlgebraEquationAction ξ y) = gaugeAlgebraEquationAction ξ (D.equationNormalization s z y) := by
  rw [gaugeAlgebraEquationAction_apply hF, gaugeAlgebraEquationAction_apply hF]
  apply equationSpace_ext
  · intro k
    fin_cases k
    · show (D.equationNormalization s z (equationRep ξ y)).fst 0 = (equationRep ξ (D.equationNormalization s z y)).fst 0
      rw [equationNormalization_fst_zero, equationRep_fst, equationRep_fst, equationNormalization_fst_zero, map_smul, InfinitesimalGaugeAlgebra.couplingScale_bracket]
    · show (D.equationNormalization s z (equationRep ξ y)).fst 1 = (equationRep ξ (D.equationNormalization s z y)).fst 1
      rw [equationNormalization_fst_one, equationRep_fst, equationRep_fst, equationNormalization_fst_one, map_smul, InfinitesimalGaugeAlgebra.couplingScale_bracket]
    · show (D.equationNormalization s z (equationRep ξ y)).fst 2 = (equationRep ξ (D.equationNormalization s z y)).fst 2
      rw [equationNormalization_fst_two, equationRep_fst, equationRep_fst, equationNormalization_fst_two, map_smul, InfinitesimalGaugeAlgebra.couplingScale_bracket]
  · rw [equationNormalization_snd, equationRep_snd, equationRep_snd, equationNormalization_snd, map_smul]

end EquationSpaceAction

open EquationSpaceAction PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath in
theorem linearizationCompActionIsMultiplication_holds [Fact LinearizationAlongGaugeOrbit] [Fact QuadraticTermForm] [Fact RealizationFieldEquationFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightProperties]
    [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] : LinearizationCompActionIsMultiplication := by
  intro D hD 𝒮 h𝒮 s
  have hF : FieldComponentProperties := Fact.out
  have hM : WeightProperties := Fact.out
  obtain ⟨βQ, βE, -, -, hE, hQ⟩ := (Fact.out : QuadraticTermForm) D hD
  set E : ℂ → EquationSpace := fun z => D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) with hEdef
  have hωA : ∀ z, connectionWeight (-z) = connectionWeight z := fun z => (hM.2.2.2.2.2.1 z).2.2.1
  refine ⟨fun z => connectionWeight z • gaugeAlgebraEquationAction.flip (E z), ?_, ?_, ?_, ?_⟩
  · intro p
    have hT := (Fact.out : ScaledDerivBoundedCalculus)
    have h1 : IsScaledDerivBounded p E := ((hT EquationSpace EquationSpace EquationSpace).2.2.2.2.2.2.2.2.2.2.2.1 p _ (hE p)).1 s
    have h2 : IsScaledDerivBounded p fun z => gaugeAlgebraEquationAction.flip (E z) := (hT EquationSpace (GaugeAlgebra →L[ℝ] EquationSpace) EquationSpace).2.2.2.2.1 gaugeAlgebraEquationAction.flip p E h1
    have h3 := (hT ℝ (GaugeAlgebra →L[ℝ] EquationSpace) (GaugeAlgebra →L[ℝ] EquationSpace)).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 p connectionWeight
      (fun z => gaugeAlgebraEquationAction.flip (E z)) hM.2.2.2.1 h2
    simpa using h3
  · intro z hz hlt
    have h0 : fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0 := (hQ s z hz).2.2 (Or.inl hlt)
    simp [hEdef, h0]
  · intro z hz
    ext γ0
    have e1 : E z = equationNegationSymmetry (E (-z)) := (hQ s z hz).2.1
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply,
      map_smul, hωA]
    rw [e1, gaugeAlgebraEquationAction_equivariant hF]
  · intro γ z hz
    have dict := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 s 0
    have hcfg : D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1 = D.referenceConfigurationAt s := by
      funext x; simp [CouplingPath.configuration, CouplingPath.variation]
    set ξ : ℂ → GaugeAlgebra := fun x => connectionWeight x • γ.1 x with hξdef
    have hfnL : gaugeAlgebraFunction ((0 : D.gaugeAlgebraLimitSubspace), γ) = ξ := by
      funext x; simp [gaugeAlgebraFunction, CouplingPath.gaugeAlgebraAngularTransport, hξdef]
    have hev : ∀ᶠ x in 𝓝 z, D.variation s (𝒮.infinitesimalAction s 0 (0, γ)).1 x = planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ x := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with x hx
      have := (dict.2.2.2 x hx).2.2.2.2.2.2 (0, γ)
      rw [hcfg, hfnL] at this
      exact this
    have hloc := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 (D.warpedMetricAt s) (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.referenceConfigurationAt s) z
      (Eventually.of_forall fun _ => ⟨rfl, rfl, rfl, rfl⟩)).2.2.2 D.couplings _ _ hev |>.1
    have hMD := hM.2.2.2.2.2.2 D hD
    have hτ : D.path.tauAt s ∈ Icc (0 : ℝ) 1 := (hMD.2.2.2.1 s).1
    have hsmooth : (D.warpedMetricAt s).IsSmoothPositiveOn WeightedPuncturedPlane.originComplement := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ hτ).1
    have hc : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) WeightedPuncturedPlane.originComplement := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ hτ (D.path.exponentsAt s)).1
    have hξ : ContDiffOn ℝ ∞ ξ WeightedPuncturedPlane.originComplement := hM.2.2.1.contDiffOn.smul (γ.2.1 0).contDiffOn
    have hlin : linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) z = equationRep (ξ z) (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) :=
      ((Fact.out : LinearizationAlongGaugeOrbit) (D.warpedMetricAt s) WeightedPuncturedPlane.originComplement hsmooth D.firstCoupling D.secondCoupling (D.referenceConfigurationAt s) ξ hc hξ).2 z hz
    rw [((dict.2.2.2 z hz).2.2.2.2.2.1 _).1, hcfg, hloc, hlin, hξdef]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply, hEdef]
    rw [← gaugeAlgebraEquationAction_apply hF, equationNormalization_gaugeAlgebraEquationAction_comm hF, map_smul]
    rfl

instance instFactSecondOrderOperatorProperties
    [Fact LinearizationAlongGaugeOrbit] [Fact QuadraticTermForm] [Fact RealizationFieldEquationFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact WeightProperties]
    [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] : Fact LinearizationCompActionIsMultiplication := ⟨linearizationCompActionIsMultiplication_holds⟩
end MonopoleEquations
