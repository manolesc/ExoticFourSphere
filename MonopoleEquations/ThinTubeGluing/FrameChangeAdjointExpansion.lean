import MonopoleEquations.ThinTubeGluing.IteratedCovariantDerivAlong
import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ThinTubeGluing.InvariantFieldNorms
import MonopoleEquations.ThinTubeGluing.FieldsRelatedByTransition
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CovariantJetEquivariance

theorem eq_sum_apply_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext m
  simp [Pi.single_apply]

theorem abs_entry_le_one_of_norm_map_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (j i : Fin 4) :
    |O (EuclideanSpace.single i 1) j| ≤ 1 := by
  have h1 := PiLp.norm_apply_le (O (EuclideanSpace.single i (1 : ℝ))) j
  rw [hO, EuclideanSpace.norm_single, Real.norm_eq_abs] at h1
  simpa using h1

theorem cotangentTensorMap_apply_eq_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]

theorem cotangentTensor_sum_smul_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : Fin 4 → CotangentTensor W) (c : Fin 4 → ℝ) (j : Fin 4) : (∑ m, c m • f m) j = ∑ m, c m • f m j := by
  simp [WithLp.ofLp_sum]

variable {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : SpinGaugeMonoid 2 2} {c : RealFourSpace → FieldSpace}

def frameChangeEntry (k : SpinGaugeMonoid 2 2) (j i : Fin 4) : ℝ := leftRightMulCLM (star k.1) (star k.2.1) (EuclideanSpace.single i 1) j

theorem fderiv_apply_frame_eq_sum_of_isTransition (htr : IsTransition e U e U ψ (fun _ => k)) : ∀ y ∈ U, ∀ i,
    fderiv ℝ ψ y (e y (EuclideanSpace.single i 1)) = ∑ j, frameChangeEntry k j i • e (ψ y) (EuclideanSpace.single j 1) := by
  intro y hy i
  have h := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (EuclideanSpace.single i 1)) (htr.isLocalIsometry.fderiv_comp_frame_eq y hy)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  conv_lhs => rw [eq_sum_apply_smul_single (SpinGaugeMonoid.frameChange (fun _ => k) y (EuclideanSpace.single i 1))]
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem differentiableAt_of_isTransition (htr : IsTransition e U e U ψ (fun _ => k)) : ∀ y ∈ U, DifferentiableAt ℝ ψ y := fun y hy =>
  ((htr.isLocalIsometry.contDiffOn.contDiffAt (htr.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hy))).differentiableAt (by simp)

theorem abs_frameChangeEntry_le_one (htr : IsTransition e U e U ψ (fun _ => k)) {x : RealFourSpace} (hx : x ∈ U) (j i : Fin 4) : |frameChangeEntry k j i| ≤ 1 :=
  abs_entry_le_one_of_norm_map_eq (htr.isLocalIsometry.norm_frameChange_apply x hx) j i

theorem potentialPart_eq_sum_adjointAction (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) : ∀ y ∈ U, ∀ i,
    potentialPart c y i = ∑ j, frameChangeEntry k j i • InfinitesimalGaugeAlgebra.adjointAction k.2.2 (potentialPart c (ψ y) j) := by
  intro y hy i
  show (c y).fst i = _
  rw [hc y hy, TubeSymmetryEquivariance.fieldSymmetryAction_fst, cotangentTensorMap_apply_eq_sum]
  rfl

theorem contDiffOn_gaugeConnection {A : GaugePotential 2 2} (h : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.gaugeConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hi : ContDiffOn ℝ ∞ (fun x => A x i) U := (piLpProj GaugeAlgebra i).contDiff.comp_contDiffOn h
  exact bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn hi

theorem adjointConnection_smul_adjointAction_eq_sum (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) (s : ℝ) :
    ∀ y ∈ U, ∀ i w, adjointConnection (potentialPart c) y i ((s • InfinitesimalGaugeAlgebra.adjointAction k.2.2) w) =
      ∑ j, frameChangeEntry k j i • (s • InfinitesimalGaugeAlgebra.adjointAction k.2.2) (adjointConnection (potentialPart c) (ψ y) j w) := by
  intro y hy i w
  have hu : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary TubeSymmetryEquivariance.isQuaternionicUnitary_bifundamentalDoubletFirstRep hk).2.2.2.2.2.1
  simp only [adjointConnection, potentialPart_eq_sum_adjointAction hc y hy i, ContinuousLinearMap.smul_apply, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hu, smul_comm]

theorem gaugeConnection_positiveAction_eq_sum (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ y ∈ U, ∀ i w, bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c) y i (bifundamentalDoubletFirstRep.positiveAction k w) =
      ∑ j, frameChangeEntry k j i • bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c) (ψ y) j w) := by
  intro y hy i w
  simp only [QuaternionicRepresentation.gaugeConnection, potentialPart_eq_sum_adjointAction hc y hy i, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TransitionSymmetryActions.infinitesimalAction_adjointAction_positiveAction hk]

theorem fieldStrength_eq_sum_adjointAction (htr : IsTransition e U e U ψ (fun _ => k)) (hcs : ContDiffOn ℝ ∞ c U)
    (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) (i j : Fin 4) : ∀ y ∈ U,
    fieldStrength e (potentialPart c) y i j = ∑ a : Fin 4 × Fin 4, ((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2)
      (fieldStrength e (potentialPart c) (ψ y) a.1 a.2) := by
  intro y hy
  have h := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition htr (TubeSymmetryEquivariance.contDiffOn_potentialPart hcs) (TubeSymmetryEquivariance.potentialPart_eq_transitionPotential_of_invariant hc) y hy).1
  rw [h, cotangentTensorMap_apply_eq_sum, cotangentTensor_sum_smul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cotangentTensorMap_apply_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ContinuousLinearMap.smul_apply, mul_smul]
  rfl

end CovariantJetEquivariance
end MonopoleEquations
