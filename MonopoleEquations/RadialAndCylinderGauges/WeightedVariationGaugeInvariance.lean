import MonopoleEquations.RadialAndCylinderGauges.ConstantGaugeFrameChangeWeightedBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

def insertTComponent : GaugeAlgebra →L[ℝ] FieldSpace :=
  orthogonalSumProd ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => GaugeAlgebra)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => GaugeAlgebra) 0) 0
def insertHComponent : GaugeAlgebra →L[ℝ] FieldSpace :=
  orthogonalSumProd ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => GaugeAlgebra)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => GaugeAlgebra) 2) 0

theorem insertTComponent_fst (a : GaugeAlgebra) (i : Fin 4) : (insertTComponent a).fst i = (Pi.single (0 : Fin 4) a : Fin 4 → GaugeAlgebra) i := rfl
theorem insertHComponent_fst_apply (a : GaugeAlgebra) (i : Fin 4) : (insertHComponent a).fst i = (Pi.single (2 : Fin 4) a : Fin 4 → GaugeAlgebra) i := rfl
theorem insertTComponent_snd (a : GaugeAlgebra) : (insertTComponent a).snd = 0 := rfl
theorem insertHComponent_snd (a : GaugeAlgebra) : (insertHComponent a).snd = 0 := rfl

theorem constGaugeFrameChange_fst_apply [Fact FrameChangeActionProperties] (a : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) : (constGaugeFrameChange a v).fst i = InfinitesimalGaugeAlgebra.adjointAction a (v.fst i) :=
  fieldSymmetryAction_one_one_fst a v i
theorem constGaugeFrameChange_snd (a : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : (constGaugeFrameChange a v).snd = bifundamentalDoubletFirstRep.groupAction a v.snd := by
  rw [constGaugeFrameChange, fieldSymmetryAction_snd, positiveAction_one_one_eq_groupAction]

section
variable [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas]

theorem gaugeAction_eq {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    planarGaugeAction m g c z = constGaugeFrameChange (g z) (c z) - Real.exp (-m.logConformalFactor z) •
      (insertTComponent (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z))) + insertHComponent (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z)))) := by
  obtain ⟨-, -, -, hG⟩ := (Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc
  obtain ⟨hAt, hAh, ha1, ha3, hph, -⟩ := hG z hz
  have he : Real.exp (m.logConformalFactor z) * Real.exp (-m.logConformalFactor z) = 1 := by rw [← Real.exp_add]; simp
  refine apply_eq_of_potentials_eq_of_spinorField_eq m _ (fun z => constGaugeFrameChange (g z) (c z) - Real.exp (-m.logConformalFactor z) •
      (insertTComponent (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z))) + insertHComponent (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z))))) z ?_ ?_ ?_ ?_ ?_
  · rw [hAt]
    simp only [potentialRe, WithLp.sub_fst, WithLp.smul_fst, WithLp.add_fst, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, constGaugeFrameChange_fst_apply, insertTComponent_fst, insertHComponent_fst_apply, map_smul, smul_sub, smul_smul, he, one_smul]
    simp
  · rw [hAh]
    simp only [potentialIm, WithLp.sub_fst, WithLp.smul_fst, WithLp.add_fst, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, constGaugeFrameChange_fst_apply, insertTComponent_fst, insertHComponent_fst_apply, map_smul, smul_sub, smul_smul, he, one_smul]
    simp
  · rw [ha1]
    simp [firstFiberPotential, constGaugeFrameChange_fst_apply, insertTComponent_fst, insertHComponent_fst_apply]
  · rw [ha3]
    simp [secondFiberPotential, constGaugeFrameChange_fst_apply, insertTComponent_fst, insertHComponent_fst_apply]
  · rw [hph]
    simp [spinorField, constGaugeFrameChange_snd, insertTComponent_snd, insertHComponent_snd]
end

section
variable [Fact FrameChangeActionProperties]

theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -, hz, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [hz]; exact hrot _ _ hn

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hn

theorem fieldSymmetryAction_mul {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := by
  obtain ⟨h1, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact (h1 k k' hk hk').1 v

theorem constGaugeFrameChange_fieldSymmetryAction_negationLift {a b : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : a * imaginaryUnitGauge = imaginaryUnitGauge * b)
    (w : FieldSpace) : constGaugeFrameChange a (fieldSymmetryAction negationLift w) = fieldSymmetryAction negationLift (constGaugeFrameChange b w) := by
  have e : ((1 : ℍ), (1 : ℍ), a) * negationLift = negationLift * ((1 : ℍ), (1 : ℍ), b) := by simp [negationLift, Prod.ext_iff, h]
  rw [constGaugeFrameChange, constGaugeFrameChange, ← fieldSymmetryAction_mul (mk_one_one_mem_unitary_spinGaugeMonoid ha) negationLift_mem_unitary, ← fieldSymmetryAction_mul negationLift_mem_unitary (mk_one_one_mem_unitary_spinGaugeMonoid hb), e]
end

theorem weightedVariation_iff [Fact WeightedVariationCharacterization] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (v : ℂ → FieldSpace) :
    WeightedVariation τ v ↔ ContDiffOn ℝ ∞ v puncturedPlane ∧ (∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) ∧
    (∃ ρ > 0, ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialRe (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialIm (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) ρ (firstFiberPotential v) ∧
      ScaledDerivBigONearOrigin (-(1 / 10)) ρ (secondFiberPotential v) ∧ ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) ρ (spinorField v)) ∧ AllDerivsWeightedL2AwayFromOrigin v :=
  ((Fact.out : WeightedVariationCharacterization) τ hτ).1 v

theorem scaledDerivBigONearOrigin_of_weightedAlgebraMap [Fact WeightedAlgebraMapProperties] {y : Fin 4 → ℝ} {l : GaugeAmbientAlgebra 2 2} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : WeightedAlgebraMap y l g) :
    ScaledDerivBigONearOrigin 0 1 g ∧ ScaledDerivBigONearOrigin (1 / 10) 1 (scaledCovariantDeriv y g) :=
  ⟨(((Fact.out : WeightedAlgebraMapProperties) y).2.1 l g h).2.1, (((Fact.out : WeightedAlgebraMapProperties) y).2.1 l g h).2.2.1⟩

section
variable [Fact FrameChangeActionProperties] [Fact WeightedAlgebraMapProperties] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOCalculus] [Fact WeightedVariationCharacterization]

theorem scaledDerivBigONearOrigin_adjointAction_groupAction {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hW : WeightedAlgebraMap y 1 g) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ScaledDerivBigONearOrigin 0 ρ (fun z => InfinitesimalGaugeAlgebra.adjointAction (g z)) ∧ ScaledDerivBigONearOrigin 0 ρ (fun z => bifundamentalDoubletFirstRep.groupAction (g z)) := by
  have hg' : ScaledDerivBigONearOrigin 0 ρ g := scaledDerivBigONearOrigin_of_radius_le one_pos (scaledDerivBigONearOrigin_of_weightedAlgebraMap hW).1 hρ h1
  exact ⟨scaledDerivBigONearOrigin_zero_comp_contDiff InfinitesimalGaugeAlgebra.contDiff_adjointAction hg', scaledDerivBigONearOrigin_zero_comp_contDiff MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.contDiff_groupAction hg'⟩

theorem weightedVariation_fieldSymmetryAction_of_weightedGauge {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} {v : ℂ → FieldSpace}
    (hW : WeightedGauge y g) (hv : WeightedVariation τ v) : WeightedVariation τ fun z => fieldSymmetryAction (1, 1, g z) (v z) := by
  have e : (fun z => fieldSymmetryAction (1, 1, g z) (v z)) = fun z => constGaugeFrameChange (g z) (v z) := rfl
  rw [e, weightedVariation_iff hτ]
  obtain ⟨hsm, heq, ⟨ρ, hρ, h0, h2, h1, h3, hp⟩, hfar⟩ := (weightedVariation_iff hτ v).1 hv
  obtain ⟨hweight, hU⟩ := hW
  have hρ' : 0 < min ρ 1 := lt_min hρ one_pos
  obtain ⟨hAd, hAct⟩ := scaledDerivBigONearOrigin_adjointAction_groupAction hweight hρ' (min_le_right _ _)
  have sh : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {a : ℝ}
      {f : ℂ → X}, ScaledDerivBigONearOrigin a ρ f → ScaledDerivBigONearOrigin a (min ρ 1) f := fun hf => scaledDerivBigONearOrigin_of_radius_le hρ hf hρ' (min_le_left _ _)
  refine ⟨(contDiff_constGaugeFrameChange.comp_contDiffOn hweight.contDiffOn).clm_apply hsm, fun z hz => ?_, ⟨min ρ 1, hρ', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hz' : -z ∈ puncturedPlane := by simpa [puncturedPlane] using hz
    rw [heq z hz]
    exact constGaugeFrameChange_fieldSymmetryAction_negationLift (hU z hz) (hU _ hz') (hweight.mul_eq_mul_apply_neg z hz) _
  · have : potentialRe (warpedMetric τ) (fun z => constGaugeFrameChange (g z) (v z)) = fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe (warpedMetric τ) v z) :=
      funext fun z => by simp [potentialRe, constGaugeFrameChange_fst_apply, map_smul]
    rw [this]; exact scaledDerivBigONearOrigin_apply hρ' hAd (sh h0)
  · have : potentialIm (warpedMetric τ) (fun z => constGaugeFrameChange (g z) (v z)) = fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm (warpedMetric τ) v z) :=
      funext fun z => by simp [potentialIm, constGaugeFrameChange_fst_apply, map_smul]
    rw [this]; exact scaledDerivBigONearOrigin_apply hρ' hAd (sh h2)
  · have : firstFiberPotential (fun z => constGaugeFrameChange (g z) (v z)) = fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (firstFiberPotential v z) :=
      funext fun z => by simp [firstFiberPotential, constGaugeFrameChange_fst_apply]
    rw [this]; exact scaledDerivBigONearOrigin_apply hρ' hAd (sh h1)
  · have : secondFiberPotential (fun z => constGaugeFrameChange (g z) (v z)) = fun z => InfinitesimalGaugeAlgebra.adjointAction (g z) (secondFiberPotential v z) :=
      funext fun z => by simp [secondFiberPotential, constGaugeFrameChange_fst_apply]
    rw [this]; exact scaledDerivBigONearOrigin_apply hρ' hAd (sh h3)
  · have : spinorField (fun z => constGaugeFrameChange (g z) (v z)) = fun z => bifundamentalDoubletFirstRep.groupAction (g z) (spinorField v z) :=
      funext fun z => by simp [spinorField, constGaugeFrameChange_snd]
    rw [this]; exact scaledDerivBigONearOrigin_apply hρ' hAct (sh hp)
  · exact allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded hsm hfar (contDiff_constGaugeFrameChange.comp_contDiffOn hweight.contDiffOn) (constGaugeFrameChange_sub_one_weightedL2_and_bounded ⟨hweight, hU⟩).2
      (ContinuousLinearMap.apply ℝ FieldSpace)
end

end FieldGaugeAction
end MonopoleEquations
