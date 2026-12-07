import MonopoleEquations.WeightedAnalysis.FibreTensorNormalization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties]
  [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem mem_gaugeGroup_spec {g : D.FibreAlgebraSectionSpace} (hg : g ∈ 𝒮.gaugeGroup) :
    scalarPart g = 1 ∧ IsSmoothUnitaryGauge originComplement (gaugeTransformation g) ∧ ∀ z ∈ originComplement, fibreAlgebraFunction g z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z) :=
  ⟨((h𝒮.mem_gaugeGroup_iff g).1 hg).1, (((Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 h𝒮).2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).1,
    fun z hz => (((h𝒮.mem_gaugeGroup_iff g).1 hg).2 z hz).2⟩

theorem gaugeAct_mul : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAct t (𝒮.mul g h) u = 𝒮.gaugeAct t g (𝒮.gaugeAct t h u) := by
  intro t g hg h hh u
  have MD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  have hA := (Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 h𝒮
  have hG : GaugeActionCoordFormulas := Fact.out
  have hsm := metric_smoothOn_puncturedPlane D hD t
  have hgh : 𝒮.mul g h ∈ 𝒮.gaugeGroup := hA.2.2.2.2.2.2.2.2.2.2.2.1 g hg h hh
  obtain ⟨-, hGg, -⟩ := mem_gaugeGroup_spec hD h𝒮 hg
  obtain ⟨-, hGh, -⟩ := mem_gaugeGroup_spec hD h𝒮 hh
  obtain ⟨-, hGgh, -⟩ := mem_gaugeGroup_spec hD h𝒮 hgh
  have hprod : IsSmoothUnitaryGauge originComplement (gaugeTransformation g * gaugeTransformation h) :=
    ⟨hGg.contDiffOn.mul hGh.contDiffOn, fun y hy => mul_mem (hGg.mem_unitary y hy) (hGh.mem_unitary y hy)⟩
  have hcu := (MD t u).1
  have hcu' := (MD t (𝒮.gaugeAct t h u)).1
  obtain ⟨hgc, hmul, -⟩ := hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation h) hGh (D.configuration t u.1) hcu
  apply (MD t (𝒮.gaugeAct t (𝒮.mul g h) u)).2.2.1
  intro z hz
  rw [(((MD t u).2.2.2 z hz).2.2.2.1 _ hgh).1, (((MD t (𝒮.gaugeAct t h u)).2.2.2 z hz).2.2.2.1 _ hg).1]
  have hev : gaugeTransformation (𝒮.mul g h) =ᶠ[𝓝 z] gaugeTransformation g * gaugeTransformation h :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun y hy => (hA.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).2 h hh y hy
  calc planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation (𝒮.mul g h)) (D.configuration t u.1) z
      = planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g * gaugeTransformation h) (D.configuration t u.1) z := gaugeAction_congr hG hsm hGgh hprod hcu hcu hz hev rfl
    _ = planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation h) (D.configuration t u.1)) z :=
        (hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation g) hGg (D.configuration t u.1) hcu).2.1 (gaugeTransformation h) hGh z hz
    _ = planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (D.configuration t (𝒮.gaugeAct t h u).1) z :=
        gaugeAction_congr hG hsm hGg hGg hgc hcu' hz EventuallyEq.rfl
          (((MD t u).2.2.2 z hz).2.2.2.1 _ hh).1.symm

end
end MonopoleEquations.FieldEquationGaugeEquivariance

namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
section
variable [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties]
  [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem equation_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (𝒮.equation t u) := by
  intro t g hg u
  have MD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  have hG : GaugeActionCoordFormulas := Fact.out
  have hL : LinearizationCoordFormulas := Fact.out
  have hF : FieldComponentProperties := Fact.out
  have hsm := metric_smoothOn_puncturedPlane D hD t
  obtain ⟨-, hGg, hT⟩ := mem_gaugeGroup_spec hD h𝒮 hg
  have hcu := (MD t u).1
  have hcu' := (MD t (𝒮.gaugeAct t g u)).1
  obtain ⟨hgc, -, -, hGz⟩ := hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation g) hGg (D.configuration t u.1) hcu
  apply rapidEquivariantSubmodule_ext
  intro z hz
  have hev : D.configuration t (𝒮.gaugeAct t g u).1 =ᶠ[𝓝 z] planarGaugeAction (D.warpedMetricAt t) (gaugeTransformation g) (D.configuration t u.1) :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun y hy => (((MD t u).2.2.2 y hy).2.2.2.1 g hg).1
  rw [((MD t (𝒮.gaugeAct t g u)).2.2.2 z hz).2.2.2.2.1, h𝒮.equationAction_apply g _ z hz, ((MD t u).2.2.2 z hz).2.2.2.2.1, hT z hz,
    actOnEquation_gaugeToFibreAlgebra hF (hGg.mem_unitary z hz),
    fieldEquations_congr hL hsm D.couplings hz (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hcu' hz) (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hgc hz) hev,
    (hGz z hz).2.2.2.2.2.2.2.2.1 D.couplings]
  exact equationNormalization_equationSymmetryAction hF (hGg.mem_unitary z hz) D t z _

theorem linearization_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.gaugeFixing t (𝒮.gaugeAct t g u) (𝒮.configAction g v) = 𝒮.gaugeFixingAction g (𝒮.gaugeFixing t u v) := by
  intro t g hg u v
  have MD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  have hG : GaugeActionCoordFormulas := Fact.out
  have hL : LinearizationCoordFormulas := Fact.out
  have hsm := metric_smoothOn_puncturedPlane D hD t
  obtain ⟨-, hGg, hT⟩ := mem_gaugeGroup_spec hD h𝒮 hg
  have hcu := (MD t u).1
  have hcu' := (MD t (𝒮.gaugeAct t g u)).1
  have hvv := (MD t v).2.1
  have hvv' := (MD t (𝒮.configAction g v)).2.1
  obtain ⟨hgc, -, -, hGz⟩ := hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation g) hGg (D.configuration t u.1) hcu
  apply rapidEquivariantSubmodule_ext
  intro z hz
  have hev : D.variation t (𝒮.configAction g v).1 =ᶠ[𝓝 z] fun y => fieldSymmetryAction (1, 1, gaugeTransformation g y) (D.variation t v.1 y) :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun y hy => (((MD t v).2.2.2 y hy).2.2.2.1 g hg).2
  have hd' : DifferentiableAt ℝ (D.variation t (𝒮.configAction g v).1) z := differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hvv' hz
  rw [(((MD t (𝒮.gaugeAct t g u)).2.2.2 z hz).2.2.2.2.2.1 (𝒮.configAction g v)).2, h𝒮.sliceAction_apply g _ z hz,
    (((MD t u).2.2.2 z hz).2.2.2.2.2.1 v).2, hT z hz, adjointPart_gaugeToFibreAlgebra,
    (linearizedEquations_and_gaugeFixingCondition_congr hL hsm D.couplings hz (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hcu' hz) (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hgc hz) hd'
      (hd'.congr_of_eventuallyEq hev.symm) (((MD t u).2.2.2 z hz).2.2.2.1 g hg).1 hev).2,
    ((hGz z hz).2.2.2.2.2.2.2.2.2.2.2.2 (D.variation t v.1) hvv D.couplings 0 isEquivariant_zero).2]
  exact gaugeNormalization_adjointAction D t z _ _

end
end MonopoleEquations.FieldEquationGaugeEquivariance

namespace MonopoleEquations.FieldEquationGaugeEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
section
variable [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties]
  [Fact TipParallelSectionProperties] {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem infinitesimalAction_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ) = 𝒮.configAction g (𝒮.infinitesimalAction t u ξ) := by
  intro t g hg u ξ
  have MD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  have hG : GaugeActionCoordFormulas := Fact.out
  have hL : LinearizationCoordFormulas := Fact.out
  have hF : FieldComponentProperties := Fact.out
  have hP := (Fact.out : TipParallelSectionProperties) D hD
  have hsm := metric_smoothOn_puncturedPlane D hD t
  obtain ⟨-, hGg, hT⟩ := mem_gaugeGroup_spec hD h𝒮 hg
  have hcu := (MD t u).1
  have hcu' := (MD t (𝒮.gaugeAct t g u)).1
  obtain ⟨hgc, -, -, -⟩ := hG (D.warpedMetricAt t) originComplement hsm (gaugeTransformation g) hGg (D.configuration t u.1) hcu
  have hξs : ContDiffOn ℝ ∞ (gaugeAlgebraFunction ξ) originComplement := (hP.2.2.2.2.2.2.1 ξ).1.contDiffOn
  have hξs' : ContDiffOn ℝ ∞ (gaugeAlgebraFunction (𝒮.infinitesimalGaugeAction g ξ)) originComplement := (hP.2.2.2.2.2.2.1 (𝒮.infinitesimalGaugeAction g ξ)).1.contDiffOn
  apply (MD t (𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ))).2.2.1
  intro z hz
  rw [configuration_apply, configuration_apply]
  congr 1
  change D.variation t (𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ)).1 z = D.variation t (𝒮.configAction g (𝒮.infinitesimalAction t u ξ)).1 z
  have hev : gaugeAlgebraFunction (𝒮.infinitesimalGaugeAction g ξ) =ᶠ[𝓝 z] fun y => InfinitesimalGaugeAlgebra.adjointAction (gaugeTransformation g y) (gaugeAlgebraFunction ξ y) :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun y hy => by
      rw [(h𝒮.gaugeAlgebraAction_apply g ξ).2 y hy, hT y hy, adjointPart_gaugeToFibreAlgebra]
  have hd' : DifferentiableAt ℝ (gaugeAlgebraFunction (𝒮.infinitesimalGaugeAction g ξ)) z := differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hξs' hz
  rw [((MD t (𝒮.gaugeAct t g u)).2.2.2 z hz).2.2.2.2.2.2 (𝒮.infinitesimalGaugeAction g ξ),
    (((MD t (𝒮.infinitesimalAction t u ξ)).2.2.2 z hz).2.2.2.1 g hg).2, ((MD t u).2.2.2 z hz).2.2.2.2.2.2 ξ,
    infinitesimalGaugeAction_congr hL hsm hz (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hcu' hz) (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hgc hz) hd' (hd'.congr_of_eventuallyEq hev.symm)
      (((MD t u).2.2.2 z hz).2.2.2.1 g hg).1 hev]
  exact infinitesimalGaugeAction_gaugeAction hG hL hF hsm hGg hcu hz (differentiableAt_of_contDiffOn_of_isOpen isOpen_puncturedPlane hξs hz)

end
end MonopoleEquations.FieldEquationGaugeEquivariance
