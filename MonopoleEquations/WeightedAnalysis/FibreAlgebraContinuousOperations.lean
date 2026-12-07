import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace FibreAlgebraOperations

def mulCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).1.choose
theorem mulCLM_apply (w w' : ModelFibreAlgebra) : mulCLM w w' = w.mul w' :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).1.choose_spec w w'
def starCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.1.choose
theorem starCLM_apply (w : ModelFibreAlgebra) : starCLM w = w.star :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.1.choose_spec w
def adjointPartCLM : ModelFibreAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.1.choose
theorem adjointPartCLM_apply (w : ModelFibreAlgebra) (ξ : GaugeAlgebra) : adjointPartCLM w ξ = w.adjointPart ξ :=
  DFunLike.congr_fun (((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.1.choose_spec w) ξ
def gaugePartCLM : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2 := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.1.choose
theorem gaugePartCLM_apply (w : ModelFibreAlgebra) : gaugePartCLM w = w.gaugePart :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.1.choose_spec w
def infinitesimalToFibreAlgebraCLM : GaugeAlgebra →L[ℝ] ModelFibreAlgebra := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1.choose
theorem infinitesimalToFibreAlgebraCLM_apply (ξ : GaugeAlgebra) : infinitesimalToFibreAlgebraCLM ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1.choose_spec ξ
theorem components_mk : ∀ (g : GaugeAmbientAlgebra 2 2) a p m, (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem mk_eta : ∀ w : ModelFibreAlgebra, FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem mulCLM_fibreOne_left (w : ModelFibreAlgebra) : mulCLM fibreOne w = w := by
  rw [mulCLM_apply, FibreAlgebra.mul, fibreOne]
  obtain ⟨h1, h2, h3, h4⟩ := components_mk (1 : GaugeAmbientAlgebra 2 2) 1 1 1
  rw [h1, h2, h3, h4, one_mul, one_mul, one_mul, one_mul, mk_eta]
theorem mulCLM_fibreOne_right (w : ModelFibreAlgebra) : mulCLM w fibreOne = w := by
  rw [mulCLM_apply, FibreAlgebra.mul, fibreOne]
  obtain ⟨h1, h2, h3, h4⟩ := components_mk (1 : GaugeAmbientAlgebra 2 2) 1 1 1
  rw [h1, h2, h3, h4, mul_one, mul_one, mul_one, mul_one, mk_eta]
theorem adjointPartCLM_fibreOne (ξ : GaugeAlgebra) : adjointPartCLM fibreOne ξ = ξ := by
  rw [adjointPartCLM_apply, fibreOne, (components_mk (1 : GaugeAmbientAlgebra 2 2) 1 1 1).2.1]; rfl

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem isRapidlyDecaying_congr [Fact ScaledDerivBoundedCalculus] {f g : ℂ → A} (hf : IsRapidlyDecaying f) (h : Set.EqOn f g originComplement) : IsRapidlyDecaying g :=
  fun p => ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g (hf p) h
theorem isRapidlyDecaying_clm_comp [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] B) {f : ℂ → A} (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => L (f z) :=
  fun p => ((Fact.out : ScaledDerivBoundedCalculus) A B B).2.2.2.2.1 L p f (hf p)
theorem isScaledDerivBounded_zero_bilinear [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} (hf : IsScaledDerivBounded 0 f)
    (hg : IsScaledDerivBounded 0 g) : IsScaledDerivBounded 0 fun z => L (f z) (g z) := by
  have := ((Fact.out : ScaledDerivBoundedCalculus) A B C).2.2.2.2.2.1 L 0 0 f g hf hg
  rwa [add_zero] at this
theorem isRapidlyDecaying_bilinear_left [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} (hf : IsRapidlyDecaying f)
    (hg : IsScaledDerivBounded 0 g) : IsRapidlyDecaying fun z => L (f z) (g z) := fun p => by
  have := ((Fact.out : ScaledDerivBoundedCalculus) A B C).2.2.2.2.2.1 L p 0 f g (hf p) hg
  rwa [add_zero] at this
theorem isRapidlyDecaying_bilinear_right [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] B →L[ℝ] C) {f : ℂ → A} {g : ℂ → B} (hf : IsScaledDerivBounded 0 f)
    (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => L (f z) (g z) := fun p => by
  have := ((Fact.out : ScaledDerivBoundedCalculus) A B C).2.2.2.2.2.1 L 0 p f g hf (hg p)
  rwa [zero_add] at this
theorem isRapidlyDecaying_add {f g : ℂ → A} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => f z + g z :=
  fun p => (hf p).add (hg p)
theorem isRapidlyDecaying_sub {f g : ℂ → A} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => f z - g z := by
  have h : (fun z => f z - g z) = f + (-1 : ℝ) • g := by
    funext z; simp [sub_eq_add_neg]
  rw [h]; exact fun p => (hf p).add ((hg p).smul (-1))
theorem isRapidlyDecaying_of_eq_zero_of_lt_slowWeight [Fact ScaledDerivBoundedCalculus] {f : ℂ → A} (hs : ContDiffOn ℝ ∞ f originComplement) (R : ℝ)
    (h : ∀ z ∈ originComplement, R < slowWeight z → f z = 0) : IsRapidlyDecaying f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.1 f R hs h
end

theorem of_mem_rapidEquivariantSubmodule {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} {f : ℂ → W}
    (hf : f ∈ rapidEquivariantSubmodule σ) : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
theorem clm_comp_mem_rapidEquivariantSubmodule [Fact ScaledDerivBoundedCalculus] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (L : W →L[ℝ] W')
    (hL : ∀ x, L (σ x) = σ' (L x)) {f : ℂ → W} (hf : f ∈ rapidEquivariantSubmodule σ) : (fun z => L (f z)) ∈ rapidEquivariantSubmodule σ' := by
  obtain ⟨h1, h2, h3⟩ := of_mem_rapidEquivariantSubmodule hf
  show IsRapidlyDecaying (fun z => L (f z)) ∧ L (f 0) = 0 ∧ ∀ z, L (f z) = σ' (L (f (-z)))
  exact ⟨isRapidlyDecaying_clm_comp L h1, by rw [h2, map_zero], fun z => by rw [h3 z, hL]⟩

theorem slowWeight_lt_three_of_mem_annulus [Fact ScaleFunctionsProperties] (z : ℂ) (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ < 1) : slowWeight z < 3 := by
  have hc := ((Fact.out : ScaleFunctionsProperties).2.1 z)
  have hx : 0 < ‖z‖ := by linarith
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hl1 : Real.log ‖z‖ < 0 := Real.log_neg hx h2
  have hl2 : 1 - ‖z‖⁻¹ ≤ Real.log ‖z‖ := Real.one_sub_inv_le_log_of_pos hx
  have hi : ‖z‖⁻¹ < 2 := by
    rw [inv_lt_comm₀ hx (by norm_num)]; linarith
  have hm : 0 ≤ (1 - diskCutoff z) * (-Real.log ‖z‖) := mul_nonneg (by linarith [hc.2.1]) (by linarith)
  unfold slowWeight
  nlinarith

def cutoffDefectScalar (z : ℂ) : ℝ := (connectionWeight z)⁻¹ * (diskCutoff z * diskCutoff z - diskCutoff z)
theorem isRapidlyDecaying_cutoffDefectScalar [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] : IsRapidlyDecaying cutoffDefectScalar := by
  have hω : IsWeight connectionWeight := (Fact.out : WeightProperties).2.2.1
  have hc : ContDiffOn ℝ ∞ diskCutoff originComplement := (Fact.out : ScaleFunctionsProperties).1.contDiffOn
  refine isRapidlyDecaying_of_eq_zero_of_lt_slowWeight ((hω.contDiffOn.inv fun z hz => (hω.pos z hz).ne').mul ((hc.mul hc).sub hc)) 3 ?_
  intro z _ hz
  have h := (Fact.out : ScaleFunctionsProperties).2.1 z
  unfold cutoffDefectScalar
  by_cases ha : ‖z‖ ≤ 1 / 2
  · rw [h.2.2.1 ha]; ring
  by_cases hb : 1 ≤ ‖z‖
  · rw [h.2.2.2 hb]; ring
  exact absurd (slowWeight_lt_three_of_mem_annulus z (by linarith) (by linarith)) (by linarith)

theorem bilinear_affine_expansion_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : E →L[ℝ] E →L[ℝ] E)
    (one P Q a b : E) (c1 c2 ch om : ℝ) (hom : om ≠ 0) (h1 : ∀ x, M one x = x) (h2 : ∀ x, M x one = x) :
    (om⁻¹ * (ch * ch - ch)) • M P Q + M (c1 • one + ch • P + om • a) b + M a (c2 • one + ch • Q + om • b) -
      om • M a b = om⁻¹ • (M (c1 • one + ch • P + om • a) (c2 • one + ch • Q + om • b) - (c1 * c2) • one -
        ch • (c1 • Q + c2 • P + M P Q)) := by
  have key : M (c1 • one + ch • P + om • a) (c2 • one + ch • Q + om • b) - (c1 * c2) • one -
      ch • (c1 • Q + c2 • P + M P Q) = (ch * ch - ch) • M P Q + om • (M (c1 • one + ch • P + om • a) b +
        M a (c2 • one + ch • Q + om • b) - om • M a b) := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h1, h2]
    module
  rw [key, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hom, one_smul]
  abel
theorem inv_smul_map_sub_eq_of_map_one_left {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : E →L[ℝ] F →L[ℝ] F) (one P a : E) (Pl η : F) (c ch om : ℝ) (hom : om ≠ 0)
    (h1 : ∀ x, M one x = x) :
    (om⁻¹ * (ch * ch - ch)) • M P Pl + M a (ch • Pl + om • η) - om • M a η + M (c • one + ch • P + om • a) η =
      om⁻¹ • (M (c • one + ch • P + om • a) (ch • Pl + om • η) - ch • (c • Pl + M P Pl)) := by
  have key : M (c • one + ch • P + om • a) (ch • Pl + om • η) - ch • (c • Pl + M P Pl) =
      (ch * ch - ch) • M P Pl + om • (M a (ch • Pl + om • η) - om • M a η + M (c • one + ch • P + om • a) η) := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h1]
    module
  rw [key, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hom, one_smul]
  abel

end FibreAlgebraOperations
end MonopoleEquations
