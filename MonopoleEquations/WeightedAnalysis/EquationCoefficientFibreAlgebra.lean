import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.WeightedAnalysis.RapidEquivariantCoefficientMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
@[simp] theorem orthogonalSum_add_fst (x y : OrthogonalSum W W') : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem orthogonalSum_add_snd (x y : OrthogonalSum W W') : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem orthogonalSum_smul_fst (c : ℝ) (x : OrthogonalSum W W') : (c • x).fst = c • x.fst := rfl
@[simp] theorem orthogonalSum_smul_snd (c : ℝ) (x : OrthogonalSum W W') : (c • x).snd = c • x.snd := rfl
@[simp] theorem orthogonalSum_toLp_fst (a : W) (b : W') : (WithLp.toLp 2 (a, b) : OrthogonalSum W W').fst = a := rfl
@[simp] theorem orthogonalSum_toLp_snd (a : W) (b : W') : (WithLp.toLp 2 (a, b) : OrthogonalSum W W').snd = b := rfl
end

@[simp] theorem mkField_fst_apply (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem fibreTensorSpace_ext {u v : FibreTensorSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2

theorem exists_continuousLinear_fibreAlgebra_mul : ∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ w w', L w w' = w.mul w' :=
  ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).1
theorem exists_continuousLinear_gaugePart : ∃ L : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2, ∀ w, L w = w.gaugePart := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem exists_continuousLinear_positivePart : ∃ L : ModelFibreAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace, ∀ w, L w = w.positivePart := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem exists_continuousLinear_adjointPart : ∃ L : ModelFibreAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra, ∀ w, L w = w.adjointPart := by
  obtain ⟨-, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem exists_continuousLinear_actOnConfig : ∃ L : ModelFibreAlgebra →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ w u, L w u = w.actOnConfig u := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem exists_continuousLinear_actOnEquation : ∃ L : ModelFibreAlgebra →L[ℝ] EquationSpace →L[ℝ] EquationSpace, ∀ w u, L w u = w.actOnEquation u := by
  obtain ⟨-, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem exists_continuousLinear_infinitesimalToFibreAlgebra : ∃ L : GaugeAlgebra →L[ℝ] ModelFibreAlgebra, ∀ ξ, L ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h
theorem fibreAlgebra_mk_projections (g : GaugeAmbientAlgebra 2 2) (a : GaugeAlgebra →L[ℝ] GaugeAlgebra) (p m : MatterSpace →L[ℝ] MatterSpace) :
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p ∧
      (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact h g a p m
theorem gaugePart_star (w : ModelFibreAlgebra) : w.star.gaugePart = star w.gaugePart := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary; exact (h w).1
theorem gaugePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := (fibreAlgebra_mk_projections _ _ _ _).1

theorem gaugePart_add (w w' : ModelFibreAlgebra) : (w + w').gaugePart = w.gaugePart + w'.gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, ← hL, ← hL, map_add]
theorem gaugePart_smul (c : ℝ) (w : ModelFibreAlgebra) : (c • w).gaugePart = c • w.gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, ← hL, map_smul]
theorem positivePart_add_apply (w w' : ModelFibreAlgebra) (v : MatterSpace) : (w + w').positivePart v = w.positivePart v + w'.positivePart v := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_positivePart; rw [← hL, ← hL, ← hL, map_add]; rfl
theorem positivePart_smul_apply (c : ℝ) (w : ModelFibreAlgebra) (v : MatterSpace) : (c • w).positivePart v = c • w.positivePart v := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_positivePart; rw [← hL, ← hL, map_smul]; rfl
theorem fibreAlgebra_add_mul (w w' x : ModelFibreAlgebra) : (w + w').mul x = w.mul x + w'.mul x := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_fibreAlgebra_mul; rw [← hL, ← hL, ← hL, map_add]; rfl
theorem fibreAlgebra_mul_add (w x x' : ModelFibreAlgebra) : w.mul (x + x') = w.mul x + w.mul x' := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_fibreAlgebra_mul; rw [← hL, ← hL, ← hL, map_add]
theorem fibreAlgebra_smul_mul (c : ℝ) (w x : ModelFibreAlgebra) : (c • w).mul x = c • w.mul x := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_fibreAlgebra_mul; rw [← hL, ← hL, map_smul]; rfl
theorem fibreAlgebra_mul_smul (c : ℝ) (w x : ModelFibreAlgebra) : w.mul (c • x) = c • w.mul x := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_fibreAlgebra_mul; rw [← hL, ← hL, map_smul]
theorem infinitesimalToFibreAlgebra_add (ξ ζ : GaugeAlgebra) : bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (ξ + ζ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ + bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ζ := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_infinitesimalToFibreAlgebra; rw [← hL, ← hL, ← hL, map_add]
theorem infinitesimalToFibreAlgebra_smul (c : ℝ) (ξ : GaugeAlgebra) : bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (c • ξ) = c • bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_infinitesimalToFibreAlgebra; rw [← hL, ← hL, map_smul]

variable [Fact FieldComponentProperties]
theorem fieldNegationSymmetry_eq_mkField (u : FieldSpace) : fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)]
    (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact h u
theorem fieldNegationSymmetry_fst (u : FieldSpace) (i : Fin 4) : (fieldNegationSymmetry u).fst i = (![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (u.fst i) := by
  rw [fieldNegationSymmetry_eq_mkField]; fin_cases i <;> simp
theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := by rw [fieldNegationSymmetry_eq_mkField]; rfl
theorem fibreTensorNegationSymmetry_snd (τ : FibreTensorSpace) : (fibreTensorNegationSymmetry τ).snd = bifundamentalDoubletFirstRep.positiveAction negationLift τ.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h τ).1
theorem fibreTensorNegationSymmetry_fst (τ : FibreTensorSpace) (i : Fin 4) : (fibreTensorNegationSymmetry τ).fst i = (![-1, 1, -1, 1] i : ℝ) • fibreNegationSymmetry (τ.fst i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h τ).2 i
theorem fibreNegationSymmetry_mul (w w' : ModelFibreAlgebra) : fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w w').1
theorem fibreNegationSymmetry_star (w : ModelFibreAlgebra) : fibreNegationSymmetry w.star = (fibreNegationSymmetry w).star := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w w).2.1
theorem fibreNegationSymmetry_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact h ξ
theorem ofGaugeAlgebra_gaugePart_fibreNegationSymmetry (w : ModelFibreAlgebra) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fibreNegationSymmetry w).gaugePart = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w).2.1
theorem actOnConfig_fibreNegationSymmetry (w : ModelFibreAlgebra) (u : FieldSpace) : (fibreNegationSymmetry w).actOnConfig (fieldNegationSymmetry u) = fieldNegationSymmetry (w.actOnConfig u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w).2.2.1 u
theorem actOnEquation_fibreNegationSymmetry (w : ModelFibreAlgebra) (y : EquationSpace) : (fibreNegationSymmetry w).actOnEquation (equationNegationSymmetry y) = equationNegationSymmetry (w.actOnEquation y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w).2.2.2.1 y
theorem adjointPart_fibreNegationSymmetry (w : ModelFibreAlgebra) (ξ : GaugeAlgebra) : (fibreNegationSymmetry w).adjointPart (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (w.adjointPart ξ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w).2.2.2.2.1 ξ
theorem positivePart_fibreNegationSymmetry (w : ModelFibreAlgebra) (v : MatterSpace) : (fibreNegationSymmetry w).positivePart (bifundamentalDoubletFirstRep.positiveAction negationLift v) = bifundamentalDoubletFirstRep.positiveAction negationLift (w.positivePart v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w).2.2.2.2.2 v
theorem couplingScale_gaugeNegationSymmetry (a : GaugeFactor 2 2 → ℝ) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.couplingScale a (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.couplingScale a ξ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties)
  exact congrArg (fun L : GaugeAlgebra →L[ℝ] GaugeAlgebra => L ξ) (h a).2.2.1

theorem ofGaugeAlgebra_mul_star_fibreNegationSymmetry (t w : ModelFibreAlgebra) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((fibreNegationSymmetry t).gaugePart * star (fibreNegationSymmetry w).gaugePart) = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (t.gaugePart * star w.gaugePart)) := by
  rw [← gaugePart_star, ← gaugePart_star, ← gaugePart_mul, ← gaugePart_mul, ← fibreNegationSymmetry_star, ← fibreNegationSymmetry_mul, ofGaugeAlgebra_gaugePart_fibreNegationSymmetry]

end MonopoleEquations.EquationCoefficientMaps
