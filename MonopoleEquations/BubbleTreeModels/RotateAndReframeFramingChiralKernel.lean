import MonopoleEquations.BubbleTreeModels.RotateAndReframeAntiSelfDualEnergy
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RotateAndReframe
variable {r s : ℕ}
variable [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact ConstantCurvatureModels]
  [Fact LocalIsometryNaturality] [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties]

theorem parallelTransport_pullbackPotential_leftMul (A : GaugePotential r s) (h : ℍ) (x y : RealFourSpace) :
    segmentParallelTransport (pullbackPotential A (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) x y = segmentParallelTransport A (leftRightMulCLM h 1 x) (leftRightMulCLM h 1 y) := by
  have := ((Fact.out : SegmentParallelTransportProperties) r s).2.1 A 0 (leftRightMulCLM h 1) x y
  simp only [zero_add] at this
  exact this

theorem framingAtInfinity_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s) (Y θ : RealFourSpace)
    (hθ : ‖θ‖ = 1) : (v.rotateAndReframe h c).transportFromInfinity Y θ = v.transportFromInfinity (leftRightMulCLM h 1 Y) (leftRightMulCLM h 1 θ) * star c := by
  obtain ⟨-, -, -, -, -, -, hinf, -, -⟩ := (Fact.out : TwoChartConnectionProperties) r s ZeroDimensionalSpace (zeroRepresentation r s) 0 zeroRepresentation_isQuaternionicUnitary v hv
  have hθ' : ‖leftRightMulCLM h 1 θ‖ = 1 := by rw [norm_leftRightMulCLM_apply hh norm_one, hθ]
  have T := ((hinf (leftRightMulCLM h 1 Y) _ hθ').2).mul_const (star c)
  show limUnder atTop (fun R : ℝ => segmentParallelTransport (v.rotateAndReframe h c).potential (Y + R • θ) Y * (v.rotateAndReframe h c).clutchingMap (Y + R • θ)) = _
  apply Tendsto.limUnder_eq
  convert T using 1
  funext R
  show segmentParallelTransport (pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) (Y + R • θ) Y * (v.clutchingMap (leftRightMulCLM h 1 (Y + R • θ)) * star c) = _
  rw [parallelTransport_pullbackPotential_leftMul, map_add, map_smul, mul_assoc]

theorem frameField_rotateAndReframe_one {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) :
    (v.rotateAndReframe h 1).framedAntiSelfDualFieldStrength y = v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 y) := by
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hf : antiSelfDualFieldStrength Frame.flat (v.rotateAndReframe h 1).potential y = antiSelfDualFieldStrength Frame.flat v.potential (leftRightMulCLM h 1 y) := (fieldStrength_pullbackPotential_leftMul hv.contDiff_potential hh y).1
  unfold TwoChartConnection.framedAntiSelfDualFieldStrength
  rw [framingAtInfinity_rotateAndReframe hv hh 1 y _ hn, star_one, mul_one, hf, map_smul, norm_leftRightMulCLM_apply hh norm_one]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem chiralOperator_rotateAndReframe {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1)
    (c : GaugeAmbientAlgebra r s) {φ : RealFourSpace → V} (hφ : ContDiff ℝ ∞ φ) (x : RealFourSpace) :
    P.chiralOperatorAdjoint Frame.flat (v.rotateAndReframe h c).potential (fun y => φ (leftRightMulCLM h 1 y)) x =
      P.quaternionMul (star h) (P.chiralOperatorAdjoint Frame.flat v.potential φ (leftRightMulCLM h 1 x)) := by
  have T := isTransition_leftRightMul (r := r) (s := s) (c := 1) hh norm_one (one_mem _)
  have E := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (P := P) (Φ := fun y => φ (leftRightMulCLM h 1 y)) hP T hv.contDiff_potential.contDiffOn
    hφ.contDiffOn (fun y _ => congrFun (pullback_leftMul_eq_transform v.potential h) y)).2
    (fun y _ => by
      show _ = P.negativeAction ((star h, star 1, 1) : SpinGaugeMonoid r s) _
      rw [negativeAction_mk_star_one_one hP]; rfl) x (mem_univ x)
  show P.chiralOperatorAdjoint Frame.flat (pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) (fun y => φ (leftRightMulCLM h 1 y)) x = _
  rw [E]
  show P.positiveAction ((star h, star 1, 1) : SpinGaugeMonoid r s) _ = _
  rw [positiveAction_mk_star_one_one hP]

theorem integrable_leftMul_comp_iff {h : ℍ} (hh : ‖h‖ = 1) (f : RealFourSpace → ℝ) :
    Integrable (fun y => f (leftRightMulCLM h 1 y)) ↔ Integrable f :=
  (leftRightMulLinearIsometryEquiv h 1 hh norm_one).measurePreserving.integrable_comp_emb
    (leftRightMulLinearIsometryEquiv h 1 hh norm_one).toHomeomorph.measurableEmbedding

theorem mem_chiralAdjointL2Kernel_rotateAndReframe_iff {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1)
    (c : GaugeAmbientAlgebra r s) (ψ : RealFourSpace → V) : ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => ψ (leftRightMulCLM h 1 y)) ∈ (v.rotateAndReframe h c).chiralAdjointL2Kernel P := by
  have hq : ∀ w, P.quaternionMul h (P.quaternionMul (star h) w) = w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, mul_star_self_of_norm_eq_one hh, hP.quaternionMul_one]; rfl
  constructor
  · rintro ⟨hs, hD, hI⟩
    refine ⟨hs.comp (leftRightMulCLM h 1).contDiff, fun y => ?_, ?_⟩
    · rw [chiralOperator_rotateAndReframe hP hv hh c hs, hD, map_zero]
    · exact (integrable_leftMul_comp_iff hh (fun y => ‖ψ y‖ ^ 2)).2 hI
  · rintro ⟨hs, hD, hI⟩
    have he : ψ = (fun y => ψ (leftRightMulCLM h 1 y)) ∘ leftRightMulCLM (star h) (star 1) :=
      funext fun z => by simp only [Function.comp_apply, leftRightMulCLM_apply_leftRightMulCLM_star hh norm_one]
    have hs' : ContDiff ℝ ∞ ψ := by rw [he]; exact hs.comp (leftRightMulCLM (star h) (star 1)).contDiff
    refine ⟨hs', fun z => ?_, (integrable_leftMul_comp_iff hh (fun y => ‖ψ y‖ ^ 2)).1 hI⟩
    have H := hD (leftRightMulCLM (star h) (star 1) z)
    rw [chiralOperator_rotateAndReframe hP hv hh c hs', leftRightMulCLM_apply_leftRightMulCLM_star hh norm_one] at H
    rw [← hq (P.chiralOperatorAdjoint Frame.flat v.potential ψ z), H, map_zero]

end

theorem flat_connectionCoeff_eq_zero (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.connectionCoeff i j k x = 0 := by
  have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a 1 := fun _ => rfl
  have hc : ∀ i j k, Frame.flat.structureCoeff i j k x = 0 := fun i j k => by
    simp [Frame.structureCoeff, VectorField.lieBracket, hv]
  simp [Frame.connectionCoeff, hc]

theorem contDiffOn_adjointConnection_coeff {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ ((adjointConnection A).cotangentTensor Frame.flat) univ := by
  classical
  refine contDiffOn_pi.2 fun i => ?_
  have hf : ∀ j, ContDiffOn ℝ ∞ (fun x => (adjointConnection A x i ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j -
      ∑ k, Frame.flat.connectionCoeff i j k x • piLpProj (InfinitesimalGaugeAlgebra r s) k)) univ := fun j => by
    simp only [flat_connectionCoeff_eq_zero, zero_smul, Finset.sum_const_zero, sub_zero]
    have h1 : ContDiff ℝ ∞ (fun x => A x i) := (contDiff_piLp 2).1 hA i
    have h2 : ContDiff ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.bracket (A x i)) := InfinitesimalGaugeAlgebra.bracket.contDiff.comp h1
    have h3 : ContDiff ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.bracket (A x i) ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j) := h2.clm_comp contDiff_const
    exact h3.contDiffOn
  have : (fun x => (adjointConnection A).cotangentTensor Frame.flat x i) = fun x => ∑ j,
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℝ (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j) ∘L
      (adjointConnection A x i ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j - ∑ k, Frame.flat.connectionCoeff i j k x • piLpProj (InfinitesimalGaugeAlgebra r s) k) := by
    funext x; ext a k
    simp [Connection.cotangentTensor, piLpCLM, Pi.single_apply]
  rw [this]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.clm_comp (hf j)

theorem firstOrderOperator_eq_principalSymbol_covariantDeriv {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol, covariantDeriv, piLpProj]

end RotateAndReframe
end MonopoleEquations
