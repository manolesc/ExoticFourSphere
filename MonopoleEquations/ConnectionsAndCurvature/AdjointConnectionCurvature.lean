import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionCurvatureIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldStrength_apply (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x i j = e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, e.structureCoeff i j k x • A x k := rfl

theorem contDiffOn_apply_of_contDiffOn {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y i) U := contDiffOn_piLp_iff.1 hA i

theorem fieldStrength_antisymm (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  rw [fieldStrength_apply, fieldStrength_apply, InfinitesimalGaugeAlgebra.bracket_anticomm (A x j)]
  simp only [Frame.structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib]
  abel

theorem adjointConnection_isMetricOn {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    (adjointConnection A).IsMetricOn U :=
  ⟨contDiffOn_pi.2 fun i => InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_apply_of_contDiffOn hA i),
   fun x _ i v w => InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket (A x i) v w⟩

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  unfold fieldStrength
  exact contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
    (((he.contDiffOn_directionalDeriv (contDiffOn_apply_of_contDiffOn hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_apply_of_contDiffOn hA i) j)).add
      ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_apply_of_contDiffOn hA i)).clm_apply (contDiffOn_apply_of_contDiffOn hA j))).sub
      (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_apply_of_contDiffOn hA k))

theorem curvature_adjointConnection {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (adjointConnection A) x i j = InfinitesimalGaugeAlgebra.bracket (fieldStrength e A x i j) := by
  have hd : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k => he.differentiableAt (contDiffOn_apply_of_contDiffOn hA k) hx
  simp only [curvature, adjointConnection]
  rw [Frame.directionalDeriv_continuousLinearMap (f := fun y => A y j) InfinitesimalGaugeAlgebra.bracket (hd j), Frame.directionalDeriv_continuousLinearMap (f := fun y => A y i) InfinitesimalGaugeAlgebra.bracket (hd i),
    fieldStrength_apply]
  simp only [map_sub, map_add, map_sum, map_smul, InfinitesimalGaugeAlgebra.bracket_bracket]

theorem bracket_bracket_eq_add (ξ η ζ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.bracket η ζ) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.bracket ξ η) ζ + InfinitesimalGaugeAlgebra.bracket η (InfinitesimalGaugeAlgebra.bracket ξ ζ) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective; simp only [map_add, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]; noncomm_ring

theorem isParallel_couplingScale (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (t : GaugeFactor r s → ℝ) :
    IsParallel e U (adjointConnection A) (adjointConnection A) fun _ => InfinitesimalGaugeAlgebra.couplingScale t :=
  ⟨contDiffOn_const, fun x _ i => by
    ext1 ξ
    simp [adjointConnection, InfinitesimalGaugeAlgebra.couplingScale_bracket]⟩

theorem adjointConnection_identities {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) :
    (adjointConnection A).IsMetricOn U ∧ ContDiffOn ℝ ∞ (fieldStrength e A) U ∧
    (∀ x ∈ U, ∀ i j, curvature e (adjointConnection A) x i j = InfinitesimalGaugeAlgebra.bracket (fieldStrength e A x i j)) ∧
    (∀ x i j, fieldStrength e A x j i = -fieldStrength e A x i j) ∧
    IsParallelBilinear U (adjointConnection A) (adjointConnection A) (adjointConnection A) InfinitesimalGaugeAlgebra.bracket ∧
    ∀ t, IsParallel e U (adjointConnection A) (adjointConnection A) fun _ => InfinitesimalGaugeAlgebra.couplingScale t :=
  ⟨adjointConnection_isMetricOn hA, contDiffOn_fieldStrength he hA, fun x hx i j => curvature_adjointConnection he hA hx i j,
   fun x i j => fieldStrength_antisymm e A x i j, fun x _ i v w => bracket_bracket_eq_add (A x i) v w, isParallel_couplingScale e U A⟩

theorem inner_quaternionMul_add_infinitesimalAction_skew {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {p : ℍ} (hp : star p = -p) (ξ : InfinitesimalGaugeAlgebra r s)
    (v w : V) : ⟪(P.quaternionMul p + P.infinitesimalAction ξ) v, w⟫ = -⟪v, (P.quaternionMul p + P.infinitesimalAction ξ) w⟫ := by
  rw [add_apply, add_apply, inner_add_left,
    inner_add_right, h.inner_quaternionMul_left, hp, h.inner_infinitesimalAction_eq_neg]
  simp only [map_neg, ContinuousLinearMap.neg_apply, inner_neg_right]; ring

theorem connections_isMetricOn {P : QuaternionicRepresentation r s V} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (h : P.IsQuaternionicUnitary)
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    (P.gaugeConnection A).IsMetricOn U ∧ (P.positiveSpinorConnection e A).IsMetricOn U ∧ (P.negativeSpinorConnection e A).IsMetricOn U := by
  refine ⟨⟨contDiffOn_pi.2 fun i => P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_apply_of_contDiffOn hA i),
    fun x _ i v w => h.inner_infinitesimalAction_eq_neg _ v w⟩, ⟨contDiffOn_pi.2 fun i =>
    (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)).add
      (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_apply_of_contDiffOn hA i)),
    fun x _ i v w => inner_quaternionMul_add_infinitesimalAction_skew h (e.star_selfDualConnectionForm x i) _ v w⟩, ⟨contDiffOn_pi.2 fun i =>
    (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_antiSelfDualConnectionForm i)).add
      (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_apply_of_contDiffOn hA i)),
    fun x _ i v w => inner_quaternionMul_add_infinitesimalAction_skew h (e.star_antiSelfDualConnectionForm x i) _ v w⟩⟩

end ConnectionCurvatureIdentities
end MonopoleEquations
