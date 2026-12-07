import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.TameBilinearProducts
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.AlgebraScaleTameBounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
def mulCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).1.choose
theorem mul_eq_mulCLM (w w' : ModelFibreAlgebra) : w.mul w' = mulCLM w w' := (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).1.choose_spec w w').symm
def starCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.1.choose
theorem star_eq_starCLM (w : ModelFibreAlgebra) : w.star = starCLM w := (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.1.choose_spec w).symm
def adjointPartCLM : ModelFibreAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.1.choose
theorem adjointPart_eq_adjointPartCLM (w : ModelFibreAlgebra) : w.adjointPart = adjointPartCLM w := (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.1.choose_spec w).symm
def gaugePartCLM : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2 := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.1.choose
theorem gaugePart_eq_gaugePartCLM (w : ModelFibreAlgebra) : w.gaugePart = gaugePartCLM w := (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.1.choose_spec w).symm
def infinitesimalToFibreAlgebraCLM : GaugeAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose
theorem infinitesimalToFibreAlgebra_eq_infinitesimalToFibreAlgebraCLM (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra) = infinitesimalToFibreAlgebraCLM ξ := (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid).2.2.2.2.2.2.2.2.2.2.1.choose_spec ξ).symm

section
variable {D : CouplingPath} {𝒮 : D.GaugeSliceSystem}

theorem scalarPart_mk_zero (u : rapidEquivariantSubmodule fibreNegationSymmetry) : scalarPart ((0, u) : D.FibreAlgebraSectionSpace) = 0 := rfl
theorem limitValue_mk_zero (u : rapidEquivariantSubmodule fibreNegationSymmetry) : limitValue ((0, u) : D.FibreAlgebraSectionSpace) = 0 := rfl
theorem fibreAlgebraFunction_mk_zero (u : rapidEquivariantSubmodule fibreNegationSymmetry) (z : ℂ) : fibreAlgebraFunction ((0, u) : D.FibreAlgebraSectionSpace) z = connectionWeight z • u.1 z := by
  simp [fibreAlgebraFunction, scalarPart_mk_zero, limitValue_mk_zero, CouplingPath.fibreAlgebraAngularTransport]
theorem gaugeAlgebraFunction_mk_zero (v : rapidEquivariantSubmodule gaugeNegationSymmetry) (z : ℂ) : gaugeAlgebraFunction ((0, v) : D.GaugeAlgebraSectionSpace) z = connectionWeight z • v.1 z := by
  simp [gaugeAlgebraFunction, CouplingPath.gaugeAlgebraAngularTransport]
theorem fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero (g : D.FibreAlgebraSectionSpace) (hc : scalarPart g = 0) (hw : limitValue g = 0) : g.1 = 0 :=
  WithLp.ofLp_injective _ (Prod.ext hc (Subtype.ext hw))

variable [Fact WeightProperties]
theorem connectionWeight_ne_zero {z : ℂ} (hz : z ∈ originComplement) : connectionWeight z ≠ 0 := ((Fact.out : WeightProperties).2.2.1.pos z hz).ne'
theorem snd_apply_eq_of_fibreAlgebraFunction_eq_smul (g : D.FibreAlgebraSectionSpace) (hc : scalarPart g = 0) (hw : limitValue g = 0) {z : ℂ} (hz : z ∈ originComplement) (V : ModelFibreAlgebra)
    (h : fibreAlgebraFunction g z = connectionWeight z • V) : g.2.1 z = V := by
  have : fibreAlgebraFunction g z = connectionWeight z • g.2.1 z := by simp [fibreAlgebraFunction, hc, hw, CouplingPath.fibreAlgebraAngularTransport]
  exact smul_right_injective ModelFibreAlgebra (connectionWeight_ne_zero hz) (this.symm.trans h)
theorem snd_apply_eq_of_gaugeAlgebraFunction_eq_smul (ξ : D.GaugeAlgebraSectionSpace) (h0 : ξ.1.1 = 0) {z : ℂ} (hz : z ∈ originComplement) (V : GaugeAlgebra)
    (h : gaugeAlgebraFunction ξ z = connectionWeight z • V) : ξ.2.1 z = V := by
  have : gaugeAlgebraFunction ξ z = connectionWeight z • ξ.2.1 z := by simp [gaugeAlgebraFunction, h0, CouplingPath.gaugeAlgebraAngularTransport]
  exact smul_right_injective GaugeAlgebra (connectionWeight_ne_zero hz) (this.symm.trans h)
end

section
variable {D : CouplingPath} {𝒮 : D.GaugeSliceSystem} [Fact WeightProperties] (h : D.IsConcreteRealization 𝒮)
include h

theorem mul_limit_section_apply (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (u : rapidEquivariantSubmodule fibreNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.mul (x, 0) (0, u)).2.1 z = mulCLM (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z) (u.1 z) := by
  obtain ⟨h1, h2, h3⟩ := h.mul_eq (x, 0) (0, u)
  refine snd_apply_eq_of_fibreAlgebraFunction_eq_smul _ ?_ ?_ hz _ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]
  · rw [h3 z hz, fibreAlgebraFunction_mk_zero, mul_eq_mulCLM]; simp
theorem mul_section_limit_apply (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (u : rapidEquivariantSubmodule fibreNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.mul (0, u) (x, 0)).2.1 z = mulCLM (u.1 z) (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z) := by
  obtain ⟨h1, h2, h3⟩ := h.mul_eq (0, u) (x, 0)
  refine snd_apply_eq_of_fibreAlgebraFunction_eq_smul _ ?_ ?_ hz _ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]
  · rw [h3 z hz, fibreAlgebraFunction_mk_zero, mul_eq_mulCLM]; simp
theorem mul_section_section_apply (u v : rapidEquivariantSubmodule fibreNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.mul (0, u) (0, v)).2.1 z = connectionWeight z • mulCLM (u.1 z) (v.1 z) := by
  obtain ⟨h1, h2, h3⟩ := h.mul_eq (0, u) (0, v)
  refine snd_apply_eq_of_fibreAlgebraFunction_eq_smul _ ?_ ?_ hz _ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]
  · rw [h3 z hz, fibreAlgebraFunction_mk_zero, fibreAlgebraFunction_mk_zero, mul_eq_mulCLM]; simp
theorem mul_limit_section_fst (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (u : rapidEquivariantSubmodule fibreNegationSymmetry) : (𝒮.mul (x, 0) (0, u)).1 = 0 := by
  obtain ⟨h1, h2, -⟩ := h.mul_eq (x, 0) (0, u)
  refine fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero _ ?_ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]
theorem mul_section_limit_fst (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (u : rapidEquivariantSubmodule fibreNegationSymmetry) : (𝒮.mul (0, u) (x, 0)).1 = 0 := by
  obtain ⟨h1, h2, -⟩ := h.mul_eq (0, u) (x, 0)
  refine fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero _ ?_ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]
theorem mul_section_section_fst (u v : rapidEquivariantSubmodule fibreNegationSymmetry) : (𝒮.mul (0, u) (0, v)).1 = 0 := by
  obtain ⟨h1, h2, -⟩ := h.mul_eq (0, u) (0, v)
  refine fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero _ ?_ ?_
  · rw [h1, scalarPart_mk_zero]; ring
  · rw [h2]; simp [scalarPart_mk_zero, limitValue_mk_zero, mul_eq_mulCLM]

theorem infinitesimalGaugeAction_limit_section_apply (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (v : rapidEquivariantSubmodule gaugeNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.infinitesimalGaugeAction (x, 0) (0, v)).2.1 z = adjointPartCLM (fibreAlgebraFunction ((x, 0) : D.FibreAlgebraSectionSpace) z) (v.1 z) := by
  obtain ⟨h1, h3⟩ := h.gaugeAlgebraAction_apply (x, 0) (0, v)
  refine snd_apply_eq_of_gaugeAlgebraFunction_eq_smul _ ?_ hz _ ?_
  · rw [h1]; simp [adjointPart_eq_adjointPartCLM]
  · rw [h3 z hz, gaugeAlgebraFunction_mk_zero, adjointPart_eq_adjointPartCLM]; simp
theorem infinitesimalGaugeAction_section_limit_apply (u : rapidEquivariantSubmodule fibreNegationSymmetry) (ζ : D.gaugeAlgebraLimitSubspace) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.infinitesimalGaugeAction (0, u) (ζ, 0)).2.1 z = adjointPartCLM (u.1 z) (gaugeAlgebraFunction ((ζ, 0) : D.GaugeAlgebraSectionSpace) z) := by
  obtain ⟨h1, h3⟩ := h.gaugeAlgebraAction_apply (0, u) (ζ, 0)
  refine snd_apply_eq_of_gaugeAlgebraFunction_eq_smul _ ?_ hz _ ?_
  · rw [h1, scalarPart_mk_zero, limitValue_mk_zero]; simp [adjointPart_eq_adjointPartCLM]
  · rw [h3 z hz, fibreAlgebraFunction_mk_zero, adjointPart_eq_adjointPartCLM]; simp
theorem infinitesimalGaugeAction_section_section_apply (u : rapidEquivariantSubmodule fibreNegationSymmetry) (v : rapidEquivariantSubmodule gaugeNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.infinitesimalGaugeAction (0, u) (0, v)).2.1 z = connectionWeight z • adjointPartCLM (u.1 z) (v.1 z) := by
  obtain ⟨h1, h3⟩ := h.gaugeAlgebraAction_apply (0, u) (0, v)
  refine snd_apply_eq_of_gaugeAlgebraFunction_eq_smul _ ?_ hz _ ?_
  · rw [h1, scalarPart_mk_zero, limitValue_mk_zero]; simp [adjointPart_eq_adjointPartCLM]
  · rw [h3 z hz, fibreAlgebraFunction_mk_zero, gaugeAlgebraFunction_mk_zero, adjointPart_eq_adjointPartCLM]; simp
theorem infinitesimalGaugeAction_limit_section_fst (x : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (v : rapidEquivariantSubmodule gaugeNegationSymmetry) : (𝒮.infinitesimalGaugeAction (x, 0) (0, v)).1 = 0 :=
  Subtype.ext (by rw [(h.gaugeAlgebraAction_apply (x, 0) (0, v)).1]; simp [adjointPart_eq_adjointPartCLM])
theorem infinitesimalGaugeAction_section_limit_fst (u : rapidEquivariantSubmodule fibreNegationSymmetry) (ζ : D.gaugeAlgebraLimitSubspace) : (𝒮.infinitesimalGaugeAction (0, u) (ζ, 0)).1 = 0 :=
  Subtype.ext (by rw [(h.gaugeAlgebraAction_apply (0, u) (ζ, 0)).1, scalarPart_mk_zero, limitValue_mk_zero]; simp [adjointPart_eq_adjointPartCLM])
theorem infinitesimalGaugeAction_section_section_fst (u : rapidEquivariantSubmodule fibreNegationSymmetry) (v : rapidEquivariantSubmodule gaugeNegationSymmetry) : (𝒮.infinitesimalGaugeAction (0, u) (0, v)).1 = 0 :=
  Subtype.ext (by rw [(h.gaugeAlgebraAction_apply (0, u) (0, v)).1, scalarPart_mk_zero, limitValue_mk_zero]; simp [adjointPart_eq_adjointPartCLM])

theorem star_section_fst (u : rapidEquivariantSubmodule fibreNegationSymmetry) : (𝒮.star (0, u)).1 = 0 :=
  fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero _ (by rw [(h.star_eq _).1, scalarPart_mk_zero]) (by rw [(h.star_eq _).2.1, limitValue_mk_zero, star_eq_starCLM, map_zero])
theorem star_section_apply (u : rapidEquivariantSubmodule fibreNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) : (𝒮.star (0, u)).2.1 z = starCLM (u.1 z) := by
  rw [(h.star_eq _).2.2 z hz, star_eq_starCLM]
theorem ofInfinitesimalGauge_section_fst (v : rapidEquivariantSubmodule gaugeNegationSymmetry) : (𝒮.ofInfinitesimalGauge (0, v)).1 = 0 :=
  fst_eq_zero_of_scalarPart_eq_zero_of_limitValue_eq_zero _ (h.ofInfinitesimalGauge_eq _).1 (by rw [(h.ofInfinitesimalGauge_eq _).2.1]; simp [infinitesimalToFibreAlgebra_eq_infinitesimalToFibreAlgebraCLM])
theorem ofInfinitesimalGauge_section_apply (v : rapidEquivariantSubmodule gaugeNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) : (𝒮.ofInfinitesimalGauge (0, v)).2.1 z = infinitesimalToFibreAlgebraCLM (v.1 z) := by
  rw [(h.ofInfinitesimalGauge_eq _).2.2 z hz, infinitesimalToFibreAlgebra_eq_infinitesimalToFibreAlgebraCLM]
theorem toInfinitesimalGauge_section_fst (u : rapidEquivariantSubmodule fibreNegationSymmetry) : (𝒮.toInfinitesimalGauge (0, u)).1 = 0 :=
  Subtype.ext (by rw [(h.toInfinitesimalGauge_eq _).1, limitValue_mk_zero, gaugePart_eq_gaugePartCLM]; simp)
theorem toInfinitesimalGauge_section_apply (u : rapidEquivariantSubmodule fibreNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) : (𝒮.toInfinitesimalGauge (0, u)).2.1 z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugePartCLM (u.1 z)) := by
  rw [(h.toInfinitesimalGauge_eq _).2 z hz, gaugePart_eq_gaugePartCLM]
end
end MonopoleEquations.AlgebraScaleTameBounds
