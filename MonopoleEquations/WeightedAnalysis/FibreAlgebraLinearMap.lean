import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep
def mulCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1.choose
theorem mulCLM_apply (w w' : ModelFibreAlgebra) : mulCLM w w' = w.mul w' := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1.choose_spec w w'
def starCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.1.choose
theorem starCLM_apply (w : ModelFibreAlgebra) : starCLM w = w.star := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.1.choose_spec w
def gaugeAdjointActionCLM : ModelFibreAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.1.choose
theorem gaugeAdjointActionCLM_apply (w : ModelFibreAlgebra) : gaugeAdjointActionCLM w = w.adjointPart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.1.choose_spec w
def plusMatterActionCLM : ModelFibreAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.1.choose
theorem plusMatterActionCLM_apply (w : ModelFibreAlgebra) : plusMatterActionCLM w = w.positivePart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.1.choose_spec w
def minusMatterActionCLM : ModelFibreAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.1.choose
theorem minusMatterActionCLM_apply (w : ModelFibreAlgebra) : minusMatterActionCLM w = w.negativePart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.1.choose_spec w
def gaugePartCLM : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2 := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.1.choose
theorem gaugePartCLM_apply (w : ModelFibreAlgebra) : gaugePartCLM w = w.gaugePart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.1.choose_spec w
def ofInfinitesimalGaugeCLM : GaugeAlgebra →L[ℝ] ModelFibreAlgebra := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1.choose
theorem ofInfinitesimalGaugeCLM_apply (ξ : GaugeAlgebra) : ofInfinitesimalGaugeCLM ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1.choose_spec ξ
theorem contDiff_gaugeToFibreAlgebra : ContDiff ℝ ∞ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra : GaugeAmbientAlgebra 2 2 → ModelFibreAlgebra) := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem gaugePart_mk (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).1
theorem adjointPart_mk (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.1
theorem positivePart_mk (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.2.1
theorem negativePart_mk (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.2.2
theorem mk_eta (w : ModelFibreAlgebra) : FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w
theorem gaugePart_star (w : ModelFibreAlgebra) : w.star.gaugePart = star w.gaugePart := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).1
theorem inner_adjointPart_star (w : ModelFibreAlgebra) (ξ ζ : GaugeAlgebra) : ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫ := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.1 ξ ζ
theorem inner_positivePart_star (w : ModelFibreAlgebra) (v v' : MatterSpace) : ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫ := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.2.1 v v'
theorem inner_negativePart_star (w : ModelFibreAlgebra) (v v' : MatterSpace) : ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫ := ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.2.2 v v'

theorem fibreAlgebra_ext {a b : ModelFibreAlgebra} (h1 : a.gaugePart = b.gaugePart) (h2 : a.adjointPart = b.adjointPart) (h3 : a.positivePart = b.positivePart) (h4 : a.negativePart = b.negativePart) : a = b := by
  rw [← mk_eta a, ← mk_eta b, h1, h2, h3, h4]

theorem gaugePart_mul (a b : ModelFibreAlgebra) : (a.mul b).gaugePart = a.gaugePart * b.gaugePart := gaugePart_mk _ _ _ _
theorem adjointPart_mul (a b : ModelFibreAlgebra) : (a.mul b).adjointPart = a.adjointPart * b.adjointPart := adjointPart_mk _ _ _ _
theorem positivePart_mul (a b : ModelFibreAlgebra) : (a.mul b).positivePart = a.positivePart * b.positivePart := positivePart_mk _ _ _ _
theorem negativePart_mul (a b : ModelFibreAlgebra) : (a.mul b).negativePart = a.negativePart * b.negativePart := negativePart_mk _ _ _ _
theorem gaugePart_sub (a b : ModelFibreAlgebra) : (a - b).gaugePart = a.gaugePart - b.gaugePart := by simp only [← gaugePartCLM_apply, map_sub]
theorem adjointPart_sub (a b : ModelFibreAlgebra) : (a - b).adjointPart = a.adjointPart - b.adjointPart := by simp only [← gaugeAdjointActionCLM_apply, map_sub]
theorem positivePart_sub (a b : ModelFibreAlgebra) : (a - b).positivePart = a.positivePart - b.positivePart := by simp only [← plusMatterActionCLM_apply, map_sub]
theorem negativePart_sub (a b : ModelFibreAlgebra) : (a - b).negativePart = a.negativePart - b.negativePart := by simp only [← minusMatterActionCLM_apply, map_sub]
theorem gaugePart_neg (a : ModelFibreAlgebra) : (-a).gaugePart = -a.gaugePart := by simp only [← gaugePartCLM_apply, map_neg]
theorem adjointPart_neg (a : ModelFibreAlgebra) : (-a).adjointPart = -a.adjointPart := by simp only [← gaugeAdjointActionCLM_apply, map_neg]
theorem positivePart_neg (a : ModelFibreAlgebra) : (-a).positivePart = -a.positivePart := by simp only [← plusMatterActionCLM_apply, map_neg]
theorem negativePart_neg (a : ModelFibreAlgebra) : (-a).negativePart = -a.negativePart := by simp only [← minusMatterActionCLM_apply, map_neg]
theorem gaugePart_fibreOne : fibreOne.gaugePart = 1 := gaugePart_mk _ _ _ _
theorem adjointPart_fibreOne : fibreOne.adjointPart = 1 := adjointPart_mk _ _ _ _
theorem positivePart_fibreOne : fibreOne.positivePart = 1 := positivePart_mk _ _ _ _
theorem negativePart_fibreOne : fibreOne.negativePart = 1 := negativePart_mk _ _ _ _
theorem gaugePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := gaugePart_mk _ _ _ _
theorem adjointPart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).adjointPart = InfinitesimalGaugeAlgebra.bracket ξ := adjointPart_mk _ _ _ _
theorem positivePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).positivePart = bifundamentalDoubletFirstRep.infinitesimalAction ξ := positivePart_mk _ _ _ _
theorem negativePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).negativePart = bifundamentalDoubletFirstRep.infinitesimalAction ξ := negativePart_mk _ _ _ _
theorem gaugePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).gaugePart = g := gaugePart_mk _ _ _ _
theorem adjointPart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := adjointPart_mk _ _ _ _

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def IsAdjoint (A' B : E →L[ℝ] E) : Prop := ∀ ξ ζ, ⟪A' ξ, ζ⟫ = ⟪ξ, B ζ⟫
theorem IsAdjoint.unique {A A' B : E →L[ℝ] E} (h : IsAdjoint A B) (h' : IsAdjoint A' B) : A = A' := by
  ext1 ξ; refine ext_inner_right ℝ fun ζ => ?_; rw [h, h']
theorem IsAdjoint.swap {A B : E →L[ℝ] E} (h : IsAdjoint A B) : IsAdjoint B A := fun ξ ζ => by
  rw [real_inner_comm, ← h, real_inner_comm]
theorem IsAdjoint.mul {A B A' B' : E →L[ℝ] E} (h : IsAdjoint A B) (h' : IsAdjoint A' B') : IsAdjoint (A' * A) (B * B') := fun ξ ζ => by
  show ⟪A' (A ξ), ζ⟫ = ⟪ξ, B (B' ζ)⟫; rw [h', h]
theorem IsAdjoint.one : IsAdjoint (1 : E →L[ℝ] E) 1 := fun _ _ => rfl
end

theorem isAdjoint_star_adjointPart (w : ModelFibreAlgebra) : IsAdjoint w.star.adjointPart w.adjointPart := inner_adjointPart_star w
theorem isAdjoint_star_positivePart (w : ModelFibreAlgebra) : IsAdjoint w.star.positivePart w.positivePart := inner_positivePart_star w
theorem isAdjoint_star_negativePart (w : ModelFibreAlgebra) : IsAdjoint w.star.negativePart w.negativePart := inner_negativePart_star w

theorem fibreAlgebra_mul_assoc (a b c : ModelFibreAlgebra) : (a.mul b).mul c = a.mul (b.mul c) := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_ <;> simp only [gaugePart_mul, adjointPart_mul, positivePart_mul, negativePart_mul, mul_assoc]
theorem mul_fibreOne (a : ModelFibreAlgebra) : a.mul fibreOne = a := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_ <;> simp only [gaugePart_mul, adjointPart_mul, positivePart_mul, negativePart_mul, gaugePart_fibreOne, adjointPart_fibreOne, positivePart_fibreOne, negativePart_fibreOne, mul_one]
theorem fibreOne_mul (a : ModelFibreAlgebra) : fibreOne.mul a = a := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_ <;> simp only [gaugePart_mul, adjointPart_mul, positivePart_mul, negativePart_mul, gaugePart_fibreOne, adjointPart_fibreOne, positivePart_fibreOne, negativePart_fibreOne, one_mul]
theorem fibreAlgebra_star_star (a : ModelFibreAlgebra) : a.star.star = a := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_
  · rw [gaugePart_star, gaugePart_star, star_star]
  · exact (isAdjoint_star_adjointPart a.star).unique (isAdjoint_star_adjointPart a).swap
  · exact (isAdjoint_star_positivePart a.star).unique (isAdjoint_star_positivePart a).swap
  · exact (isAdjoint_star_negativePart a.star).unique (isAdjoint_star_negativePart a).swap
theorem fibreAlgebra_star_mul (a b : ModelFibreAlgebra) : (a.mul b).star = b.star.mul a.star := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_
  · rw [gaugePart_star, gaugePart_mul, gaugePart_mul, gaugePart_star, gaugePart_star, star_mul]
  · rw [adjointPart_mul]; refine (isAdjoint_star_adjointPart _).unique ?_; rw [adjointPart_mul]; exact (isAdjoint_star_adjointPart a).mul (isAdjoint_star_adjointPart b)
  · rw [positivePart_mul]; refine (isAdjoint_star_positivePart _).unique ?_; rw [positivePart_mul]; exact (isAdjoint_star_positivePart a).mul (isAdjoint_star_positivePart b)
  · rw [negativePart_mul]; refine (isAdjoint_star_negativePart _).unique ?_; rw [negativePart_mul]; exact (isAdjoint_star_negativePart a).mul (isAdjoint_star_negativePart b)
theorem star_fibreOne : fibreOne.star = fibreOne := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_
  · rw [gaugePart_star, gaugePart_fibreOne, star_one]
  · rw [adjointPart_fibreOne]; refine (isAdjoint_star_adjointPart _).unique ?_; rw [adjointPart_fibreOne]; exact IsAdjoint.one
  · rw [positivePart_fibreOne]; refine (isAdjoint_star_positivePart _).unique ?_; rw [positivePart_fibreOne]; exact IsAdjoint.one
  · rw [negativePart_fibreOne]; refine (isAdjoint_star_negativePart _).unique ?_; rw [negativePart_fibreOne]; exact IsAdjoint.one
theorem fibreAlgebra_mul_neg (a b : ModelFibreAlgebra) : a.mul (-b) = -a.mul b := by simp only [← mulCLM_apply, map_neg]
theorem fibreAlgebra_neg_mul (a b : ModelFibreAlgebra) : (-a).mul b = -a.mul b := by
  simp only [← mulCLM_apply, map_neg, ContinuousLinearMap.neg_apply]

theorem star_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).star = -bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_
  · rw [gaugePart_star, gaugePart_neg, gaugePart_infinitesimalToFibreAlgebra, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra]
  · rw [adjointPart_neg]; refine (isAdjoint_star_adjointPart _).unique ?_; rw [adjointPart_infinitesimalToFibreAlgebra]
    intro a b; simp only [ContinuousLinearMap.neg_apply, inner_neg_left]; rw [InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, neg_neg]
  · rw [positivePart_neg]; refine (isAdjoint_star_positivePart _).unique ?_; rw [positivePart_infinitesimalToFibreAlgebra]
    intro a b; simp only [ContinuousLinearMap.neg_apply, inner_neg_left]; rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_infinitesimalAction_eq_neg]; ring
  · rw [negativePart_neg]; refine (isAdjoint_star_negativePart _).unique ?_; rw [negativePart_infinitesimalToFibreAlgebra]
    intro a b; simp only [ContinuousLinearMap.neg_apply, inner_neg_left]; rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_infinitesimalAction_eq_neg]; ring
theorem infinitesimalToFibreAlgebra_bracket (ζ ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ζ : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) - (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ζ) =
    bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.bracket ζ ξ) := by
  refine fibreAlgebra_ext ?_ ?_ ?_ ?_
  · rw [gaugePart_sub, gaugePart_mul, gaugePart_mul, gaugePart_infinitesimalToFibreAlgebra, gaugePart_infinitesimalToFibreAlgebra, gaugePart_infinitesimalToFibreAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]
  · rw [adjointPart_sub, adjointPart_mul, adjointPart_mul, adjointPart_infinitesimalToFibreAlgebra, adjointPart_infinitesimalToFibreAlgebra, adjointPart_infinitesimalToFibreAlgebra, InfinitesimalGaugeAlgebra.bracket_bracket]
  · rw [positivePart_sub, positivePart_mul, positivePart_mul, positivePart_infinitesimalToFibreAlgebra, positivePart_infinitesimalToFibreAlgebra, positivePart_infinitesimalToFibreAlgebra, bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_bracket]
  · rw [negativePart_sub, negativePart_mul, negativePart_mul, negativePart_infinitesimalToFibreAlgebra, negativePart_infinitesimalToFibreAlgebra, negativePart_infinitesimalToFibreAlgebra, bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_bracket]
end TorusPathConjugation
end MonopoleEquations
