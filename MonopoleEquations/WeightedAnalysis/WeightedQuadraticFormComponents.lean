import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.WeightedQuadraticForm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
end
@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
@[simp] theorem connectionComponent_apply (i : Fin 4) (u : FieldSpace) : connectionComponent i u = u.fst i := rfl
@[simp] theorem spinorComponent_apply (u : FieldSpace) : spinorComponent u = u.snd := rfl
@[simp] theorem equationComponent_apply (k : Fin 3) (y : EquationSpace) : equationComponent k y = y.fst k := rfl
@[simp] theorem equationSpinorComponent_apply (y : EquationSpace) : equationSpinorComponent y = y.snd := rfl
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkFieldCLM_apply_fst (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (i : Fin 4) :
    (mkFieldCLM a φ x).fst i = a i x := rfl
@[simp] theorem mkFieldCLM_apply_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_apply_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_apply_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkEquationCLM y φ x).snd = φ x := rfl
end
theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ k, u.fst k = v.fst k) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2

theorem bifundamentalDoubletFirstRep_equationQuadraticPart_fst (t : GaugeFactor 2 2 → ℝ) (a b : FieldSpace) (k : Fin 3) : (bifundamentalDoubletFirstRep.equationQuadraticPart t a b).fst k =
    (1 / 2 : ℝ) • (![InfinitesimalGaugeAlgebra.bracket (a.fst 0) (b.fst 1) - InfinitesimalGaugeAlgebra.bracket (a.fst 1) (b.fst 0) + (InfinitesimalGaugeAlgebra.bracket (a.fst 2) (b.fst 3) - InfinitesimalGaugeAlgebra.bracket (a.fst 3) (b.fst 2)),
      InfinitesimalGaugeAlgebra.bracket (a.fst 0) (b.fst 2) - InfinitesimalGaugeAlgebra.bracket (a.fst 2) (b.fst 0) + (InfinitesimalGaugeAlgebra.bracket (a.fst 3) (b.fst 1) - InfinitesimalGaugeAlgebra.bracket (a.fst 1) (b.fst 3)),
      InfinitesimalGaugeAlgebra.bracket (a.fst 0) (b.fst 3) - InfinitesimalGaugeAlgebra.bracket (a.fst 3) (b.fst 0) + (InfinitesimalGaugeAlgebra.bracket (a.fst 1) (b.fst 2) - InfinitesimalGaugeAlgebra.bracket (a.fst 2) (b.fst 1))] k) -
    InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k a.snd b.snd) := by
  fin_cases k <;> rfl
theorem equationQuadraticPart_snd (t : GaugeFactor 2 2 → ℝ) (a b : FieldSpace) :
    (bifundamentalDoubletFirstRep.equationQuadraticPart t a b).snd = ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a.fst i) b.snd) := rfl

theorem conjImMatrix_imaginaryUnits_one (k l : Fin 3) : conjImMatrix (imaginaryUnits 1) k l = if k = l then (![-1, 1, -1] k : ℝ) else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]
theorem smul_star_quaternionBasis_mul_imaginaryUnits_one (i : Fin 4) : (![-1, 1, -1, 1] i : ℝ) • (star (quaternionBasis i) * imaginaryUnits 1) = -(imaginaryUnits 1 * star (quaternionBasis i)) := by
  fin_cases i <;> ext <;> simp [quaternionBasis, imaginaryUnits]
theorem signed_gaugeNegationSymmetry_apply (u : FieldSpace) (i : Fin 4) : (![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] : Fin 4 → GaugeAlgebra) i =
    (![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (u.fst i) := by
  fin_cases i <;> simp
theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
theorem positiveAction_negationLift (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift v = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) := rfl
theorem polarizedMomentMap_positiveAction_negationLift (hn : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) (a b : MatterSpace) (k : Fin 3) :
    bifundamentalDoubletFirstRep.polarizedMomentMap k (bifundamentalDoubletFirstRep.positiveAction negationLift a) (bifundamentalDoubletFirstRep.positiveAction negationLift b) = (![-1, 1, -1] k : ℝ) • gaugeNegationSymmetry (bifundamentalDoubletFirstRep.polarizedMomentMap k a b) := by
  rw [positiveAction_negationLift, positiveAction_negationLift, bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_quaternionMul, Fin.sum_univ_three]
  simp only [conjImMatrix_imaginaryUnits_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hn]
  fin_cases k <;> simp [gaugeNegationSymmetry]

theorem infinitesimalAction_gaugeNegationSymmetry_groupAction (hn : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : GaugeAlgebra) (w : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction (gaugeNegationSymmetry x) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge w) = bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.infinitesimalAction x w) := by
  have := congrArg (fun L => L w) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hn x)
  simpa [gaugeNegationSymmetry] using this.symm
theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (p : ℍ) (w : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul p w) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g w) := by
  have := congrArg (fun L => L w) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g p)
  simpa using this
theorem quaternionMul_mul_apply (p p' : ℍ) (w : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.quaternionMul p' w) = bifundamentalDoubletFirstRep.quaternionMul (p * p') w := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl
theorem equationQuadraticPart_fieldNegationSymmetry (hn : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hX : ∀ u : FieldSpace, fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd))
    (hY : ∀ y : EquationSpace, (equationNegationSymmetry y).fst 0 = -gaugeNegationSymmetry (y.fst 0) ∧ (equationNegationSymmetry y).fst 1 = gaugeNegationSymmetry (y.fst 1) ∧ (equationNegationSymmetry y).fst 2 = -gaugeNegationSymmetry (y.fst 2) ∧
      (equationNegationSymmetry y).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift y.snd) (t : GaugeFactor 2 2 → ℝ) (a b : FieldSpace) :
    bifundamentalDoubletFirstRep.equationQuadraticPart t (fieldNegationSymmetry a) (fieldNegationSymmetry b) = equationNegationSymmetry (bifundamentalDoubletFirstRep.equationQuadraticPart t a b) := by
  apply equationSpace_ext
  · have hYk : ∀ (y : EquationSpace) (k : Fin 3), (equationNegationSymmetry y).fst k = (![-1, 1, -1] k : ℝ) • gaugeNegationSymmetry (y.fst k) := by
      intro y k; fin_cases k <;> simp [(hY y).1, (hY y).2.1, (hY y).2.2.1]
    intro k
    rw [hYk, bifundamentalDoubletFirstRep_equationQuadraticPart_fst, bifundamentalDoubletFirstRep_equationQuadraticPart_fst, hX a, hX b]
    simp only [mkField_fst, mkField_snd]
    rw [polarizedMomentMap_positiveAction_negationLift hn]
    fin_cases k <;> simp [gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hn, map_sub, map_add, map_smul, map_neg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction] <;> module
  · rw [equationQuadraticPart_snd, hX a, hX b, (hY _).2.2.2, equationQuadraticPart_snd]
    simp only [mkField_fst, mkField_snd, signed_gaugeNegationSymmetry_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [QuaternionicRepresentation.symbol]
    have e1 : bifundamentalDoubletFirstRep.infinitesimalAction ((![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (a.fst i)) (bifundamentalDoubletFirstRep.positiveAction negationLift b.snd) =
        (![-1, 1, -1, 1] i : ℝ) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.infinitesimalAction (a.fst i) b.snd)) := by
      rw [map_smul, ContinuousLinearMap.smul_apply, positiveAction_negationLift, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary, infinitesimalAction_gaugeNegationSymmetry_groupAction hn]
    rw [e1, map_smul, quaternionMul_mul_apply, positiveAction_negationLift, groupAction_quaternionMul_apply, quaternionMul_mul_apply, ← ContinuousLinearMap.smul_apply,
      ← map_smul, smul_star_quaternionBasis_mul_imaginaryUnits_one, map_neg, ContinuousLinearMap.neg_apply]

theorem inner_infinitesimalActionDual (v w : MatterSpace) (ξ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual v w, ξ⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    GaugeAlgebraCoordinates.inner_basisVector]
  simp [QuaternionicRepresentation.infinitesimalActionDual, mul_comm]
theorem infinitesimalActionDual_positiveAction_negationLift (hn : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2)) (a b : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.positiveAction negationLift a) (bifundamentalDoubletFirstRep.positiveAction negationLift b) = gaugeNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalActionDual a b) := by
  refine ext_inner_right ℝ fun ξ => ?_
  have hAd : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) = ξ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hn, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [inner_infinitesimalActionDual, positiveAction_negationLift, positiveAction_negationLift, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_quaternionMul, norm_imaginaryUnits, one_pow, one_mul]
  conv_lhs => rw [← hAd]
  rw [show InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) from rfl, infinitesimalAction_gaugeNegationSymmetry_groupAction hn, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hn,
    ← inner_infinitesimalActionDual, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
def matterInclusion : MatterSpace →L[ℝ] FieldSpace := mkFieldCLM (fun _ => 0) (ContinuousLinearMap.id ℝ MatterSpace)
theorem exists_continuousBilinear_eq_infinitesimalActionDual : ∃ L : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra, ∀ a b, L a b = bifundamentalDoubletFirstRep.infinitesimalActionDual a b := by
  obtain ⟨L, hL⟩ := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨-(L.bilinearComp matterInclusion matterInclusion), fun a b => ?_⟩
  simp [hL, QuaternionicRepresentation.gaugeFixingQuadraticPart, matterInclusion]
theorem exists_continuousBilinear_eq_gaugeFixingQuadratic (D : CouplingPath) : ∃ L : FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra, ∀ u v, L u v = D.gaugeFixingQuadratic u v := by
  obtain ⟨M, hM⟩ := exists_continuousBilinear_eq_infinitesimalActionDual
  refine ⟨-(∑ i, InfinitesimalGaugeAlgebra.bracket.bilinearComp (connectionComponent i) (connectionComponent i)) -
    (2 : ℝ) • ((ContinuousLinearMap.compL ℝ MatterSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.couplings)).comp M).bilinearComp spinorComponent spinorComponent, fun u v => ?_⟩
  simp [hM, ModelDeformationComplex.CouplingPath.gaugeFixingQuadratic]
theorem gaugeFixingQuadratic_fieldNegationSymmetry (D : CouplingPath) (hn : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hX : ∀ u : FieldSpace, fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd))
    (a b : FieldSpace) : D.gaugeFixingQuadratic (fieldNegationSymmetry a) (fieldNegationSymmetry b) = gaugeNegationSymmetry (D.gaugeFixingQuadratic a b) := by
  simp only [ModelDeformationComplex.CouplingPath.gaugeFixingQuadratic, map_sub, map_neg, map_sum, map_smul]
  rw [hX a, hX b]
  simp only [mkField_fst, mkField_snd, signed_gaugeNegationSymmetry_apply, infinitesimalActionDual_positiveAction_negationLift hn]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hn]
    fin_cases i <;> simp
  · simp [gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
end MonopoleEquations.WeightedQuadraticForm
