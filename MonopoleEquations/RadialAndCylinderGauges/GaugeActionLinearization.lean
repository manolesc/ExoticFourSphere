import MonopoleEquations.RadialAndCylinderGauges.GaugeInvariantDensities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeActionFormulas
open PlanarFieldEquations
private theorem continuousSMul_fieldStrength : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_fieldStrength

theorem deformationOperator_neg (t : GaugeFactor 2 2 → ℝ) (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (u : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    bifundamentalDoubletFirstRep.deformationOperator t e A Φ (fun y => -u y) x = -bifundamentalDoubletFirstRep.deformationOperator t e A Φ u x := by
  have h1 : (fun y => (-u y).fst) = fun y => -(u y).fst := by funext y; simp
  have h2 : (fun y => (-u y).snd) = fun y => -(u y).snd := by funext y; simp
  simp only [QuaternionicRepresentation.deformationOperator, h1, h2]
  simp [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.zerothOrderDeformation, QuaternionicRepresentation.infinitesimalActionDual, QuaternionicRepresentation.scaledMomentMap, Finset.sum_neg_distrib]
  rw [add_comm (-_)]
  congr 1
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg] <;>
      rw [← Finset.sum_neg_distrib] <;> exact Finset.sum_congr rfl fun i _ => (neg_add _ _).symm
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · ext α; simp
      · ext a; simp
    · simp

theorem linearizedEquations_neg (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c w : ℂ → FieldSpace) (z : ℂ) : linearizedEquations t m c (-w) z = -linearizedEquations t m c w z := by
  have h := deformationOperator_neg t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun x => w (planeComplexCoord x)) (complexEmbedding z)
  simp only [linearizedEquations, Pi.neg_apply]
  rw [h]
  rfl

def quadraticRemainder (t : GaugeFactor 2 2 → ℝ) (w : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  WithLp.toLp 2 (selfDualComponents _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket ((w z).fst i) ((w z).fst j)) -
    bifundamentalDoubletFirstRep.scaledMomentMap t (w z).snd (w z).snd, ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction ((w z).fst i) (w z).snd))

theorem quadraticRemainder_neg (t : GaugeFactor 2 2 → ℝ) (w : ℂ → FieldSpace) (z : ℂ) : quadraticRemainder t (-w) z = quadraticRemainder t w z := by
  simp [quadraticRemainder, QuaternionicRepresentation.scaledMomentMap]

theorem fieldEquations_add (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) {c w : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hw : DifferentiableAt ℝ w z) : fieldEquations t m (c + w) z = fieldEquations t m c z + linearizedEquations t m c w z + quadraticRemainder t w z := by
  have fd : ∀ {c : ℂ → FieldSpace}, DifferentiableAt ℝ c z → DifferentiableAt ℝ (fun y => (c y).fst) z ∧
      DifferentiableAt ℝ (fun y => (c y).snd) z := fun hc =>
    ⟨(orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z hc, (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z hc⟩
  have hq := (Fact.out : DeformationExpansion).equations_add_eq_linear_add_quadratic (P := bifundamentalDoubletFirstRep) t (e := m.orthonormalFrame) (A := liftedPotential c) (a := liftedPotential w) (Φ := liftedSpinor c)
    (φ := liftedSpinor w) (x := complexEmbedding z) bifundamentalDoubletFirstRep_isQuaternionicUnitary (differentiableAt_comp_complexCoord (fd hc).1) (differentiableAt_comp_complexCoord (fd hw).1) (differentiableAt_comp_complexCoord (fd hc).2)
    (differentiableAt_comp_complexCoord (fd hw).2)
  have e1 : liftedPotential (c + w) = liftedPotential c + liftedPotential w := by funext y; simp [liftedPotential]
  have e2 : liftedSpinor (c + w) = liftedSpinor c + liftedSpinor w := by funext y; simp [liftedSpinor]
  have e3 : (fun y => (WithLp.toLp 2 (liftedPotential w y, liftedSpinor w y) : FieldSpace)) = fun x => w (planeComplexCoord x) := rfl
  have e4 : liftedPotential w (complexEmbedding z) = (w z).fst := by simp [liftedPotential, complexCoord_complexEmbedding]
  have e5 : liftedSpinor w (complexEmbedding z) = (w z).snd := by simp [liftedSpinor, complexCoord_complexEmbedding]
  rw [e3, e4, e5] at hq
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [fieldEquations, e1, e2, hq.1]
    simp [linearizedEquations, quadraticRemainder]
  · simp only [fieldEquations, e1, e2, hq.2]
    simp [linearizedEquations, quadraticRemainder]

theorem two_smul_linearizedEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) {c w : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hw : DifferentiableAt ℝ w z) : (2 : ℝ) • linearizedEquations t m c w z = fieldEquations t m (c + w) z - fieldEquations t m (c + -w) z := by
  rw [fieldEquations_add t m hc hw, fieldEquations_add t m hc hw.neg, linearizedEquations_neg, quadraticRemainder_neg, two_smul]
  abel

theorem gaugeAction_add (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c w : ℂ → FieldSpace) (y : ℂ) :
    planarGaugeAction m g (c + w) y = planarGaugeAction m g c y + fieldSymmetryAction (1, 1, g y) (w y) := by
  refine fieldSpace_ext (fun i => ?_) ?_
  · simp only [gaugeAction_fst_directionalDeriv, WithLp.add_fst, PiLp.add_apply, Pi.add_apply, fieldSymmetryAction_one_one_fst, map_add]
    abel
  · simp [gaugeAction_snd, fieldSymmetryAction_one_one_snd, map_add]

theorem contDiffOn_fieldSymmetryAction {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun y => fieldSymmetryAction (1, 1, g y) (v y)) U := by
  refine contDiffOn_of_fst_snd (fun i => ?_) ?_
  · simp only [fieldSymmetryAction_one_one_fst]
    exact (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_fst_apply hv i)
  · simp only [fieldSymmetryAction_one_one_snd]
    exact (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_field_snd hv)

theorem linearizedEquations_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) (t : GaugeFactor 2 2 → ℝ)
    {z : ℂ} (hz : z ∈ U) :
    linearizedEquations t m (planarGaugeAction m g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) z = equationSymmetryAction (1, 1, g z) (linearizedEquations t m c v z) := by
  have h1 := two_smul_linearizedEquations t m (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_gaugeAction hm hg hc) hz) (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_fieldSymmetryAction hg hv) hz)
  have h2 := two_smul_linearizedEquations t m (differentiableAt_of_contDiffOn hm.isOpen hc hz) (differentiableAt_of_contDiffOn hm.isOpen hv hz)
  have e1 : planarGaugeAction m g c + (fun y => fieldSymmetryAction (1, 1, g y) (v y)) = planarGaugeAction m g (c + v) := by
    funext y; rw [gaugeAction_add]; rfl
  have e2 : planarGaugeAction m g c + -(fun y => fieldSymmetryAction (1, 1, g y) (v y)) = planarGaugeAction m g (c + -v) := by
    funext y; rw [gaugeAction_add]; simp
  rw [e1, e2, fieldEquations_gaugeAction hm hg (c := c + v) (hc.add hv) t hz,
    fieldEquations_gaugeAction hm hg (c := c + -v) (hc.add hv.neg) t hz, ← map_sub, ← h2,
    map_smul] at h1
  exact smul_right_injective EquationSpace (two_ne_zero (α := ℝ)) h1

theorem perturbedLinearization_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) (t : GaugeFactor 2 2 → ℝ)
    (e : ℂ → BoundedPolynomialMap) {z : ℂ} (hz : z ∈ U) (he : (e z).IsEquivariant) :
    perturbedLinearization t m e (planarGaugeAction m g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) z = equationSymmetryAction (1, 1, g z) (perturbedLinearization t m e c v z) := by
  unfold perturbedLinearization
  rw [linearizedEquations_gaugeAction hm hg hc hv t hz, gaugeAction_snd, fieldSymmetryAction_one_one_snd, fderiv_eval_groupAction_of_isEquivariant he (hg.mem_unitary z hz), map_sub]

theorem gaugeFixingCondition_gaugeAction [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (c : ℂ → FieldSpace) {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) (t : GaugeFactor 2 2 → ℝ) {z : ℂ} (hz : z ∈ U) :
    gaugeFixingCondition t m (planarGaugeAction m g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (gaugeFixingCondition t m c v z) := by
  have ep : liftedPotential (fun y => fieldSymmetryAction (1, 1, g y) (v y)) = fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g (planeComplexCoord y))) (liftedPotential v y) := by
    funext y; refine PiLp.ext fun i => ?_
    rw [cotangentTensorMap_one_apply]; simp [liftedPotential, fieldSymmetryAction_one_one_fst]
  have hd : DifferentiableAt ℝ (liftedPotential v) (complexEmbedding z) :=
    differentiableAt_comp_complexCoord ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z (differentiableAt_of_contDiffOn hm.isOpen hv hz))
  unfold gaugeFixingCondition
  rw [ep, ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize (W := InfinitesimalGaugeAlgebra 2 2) m.orthonormalFrame (adjointConnection (liftedPotential (planarGaugeAction m g c))) _ (complexEmbedding z)).1,
    ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize (W := InfinitesimalGaugeAlgebra 2 2) m.orthonormalFrame (adjointConnection (liftedPotential c)) _ (complexEmbedding z)).1, divergence_gaugeAction hm hg c hz hd,
    gaugeAction_snd, fieldSymmetryAction_one_one_snd, infinitesimalActionDual_groupAction (hg.mem_unitary z hz), InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  simp only [map_sub, map_neg, map_smul]

end GaugeActionFormulas
end MonopoleEquations
