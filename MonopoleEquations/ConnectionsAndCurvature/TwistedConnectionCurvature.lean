import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentPointwiseBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem contDiffOn_connectionFormICoeff {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  refine contDiffOn_toLp fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y i) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i
  refine ((contDiffOn_const (c := imaginaryUnits 0)).inner ℝ h1).congr fun y _ => ?_
  rw [← MonopoleEquations.QuaternionicConnectionTensor.imCoords_eq_inner]; rfl

theorem contDiffOn_scaledComplexGradient {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U :=
  (((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)).const_smul (-c))

theorem twistedConnection_isMetricOn (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) :
    (P.twistedConnection e A θ).IsMetricOn U := by
  refine ⟨contDiffOn_pi.2 fun i => ?_, fun x _ i v w => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y => e.connectionFormICoeff y i + θ y i) U :=
      (contDiffOn_piLp_iff.1 (contDiffOn_connectionFormICoeff he) i).add (contDiffOn_piLp_iff.1 hθ i)
    exact (h1.smul contDiffOn_const).add (P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_piLp_iff.1 hA i))
  · simp only [QuaternionicRepresentation.twistedConnection, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.inner_quaternionMul_imaginaryUnits_eq_neg, h.inner_infinitesimalAction_eq_neg]
    ring

theorem commutator_smul_quaternionMul_add_infinitesimalAction (h : P.IsQuaternionicUnitary) (a b : ℝ) (ξ η : InfinitesimalGaugeAlgebra r s) :
    (a • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction ξ) * (b • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction η) -
      (b • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction η) * (a • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction ξ) =
      P.infinitesimalAction ξ * P.infinitesimalAction η - P.infinitesimalAction η * P.infinitesimalAction ξ := by
  have h1 := h.infinitesimalAction_mul_quaternionMul_comm ξ (imaginaryUnits 0)
  have h2 := h.infinitesimalAction_mul_quaternionMul_comm η (imaginaryUnits 0)
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h1, h2]
  module

theorem curvature_twistedConnection (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) :
    curvature e (P.twistedConnection e A θ) x i j = P.infinitesimalAction (fieldStrength e A x i j) +
      antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) i j • P.quaternionMul (imaginaryUnits 0) := by
  have hα : DifferentiableAt ℝ (fun y => e.connectionFormICoeff y + θ y) x := he.differentiableAt ((contDiffOn_connectionFormICoeff he).add hθ) hx
  have hαc : ∀ k, DifferentiableAt ℝ (fun y => e.connectionFormICoeff y k + θ y k) x := fun k =>
    he.differentiableAt ((contDiffOn_piLp_iff.1 (contDiffOn_connectionFormICoeff he) k).add (contDiffOn_piLp_iff.1 hθ k)) hx
  have hAc : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k =>
    he.differentiableAt (contDiffOn_piLp_iff.1 hA k) hx
  have hd : ∀ k l, e.directionalDeriv k (fun y => P.twistedConnection e A θ y l) x =
      e.directionalDeriv k (fun y => e.connectionFormICoeff y l + θ y l) x • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (e.directionalDeriv k (fun y => A y l) x) := by
    intro k l
    have e1 := Frame.directionalDeriv_add (e := e) (i := k) ((hαc l).smul_const (P.quaternionMul (imaginaryUnits 0)))
      (P.infinitesimalAction.differentiableAt.comp x (hAc l) : DifferentiableAt ℝ (fun y => P.infinitesimalAction (A y l)) x)
    have e2 := Frame.directionalDeriv_smul (e := e) (i := k) (hαc l) (differentiableAt_const (P.quaternionMul (imaginaryUnits 0)))
    have e3 := Frame.directionalDeriv_continuousLinearMap (e := e) (i := k) P.infinitesimalAction (hAc l)
    simp only [Frame.directionalDeriv_const, smul_zero, add_zero, Function.comp_def] at e1 e2 e3
    show e.directionalDeriv k (fun y => (e.connectionFormICoeff y l + θ y l) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (A y l)) x = _
    rw [e1, e2, e3]
  have hcov : ∀ k l, covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x k l =
      e.directionalDeriv k (fun y => e.connectionFormICoeff y l + θ y l) x - ∑ m, e.connectionCoeff k l m x * (e.connectionFormICoeff x m + θ x m) := by
    intro k l
    rw [covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hα]
    simp [covariantDerivAlong]
  have hl : ∑ m, e.connectionCoeff i j m x * (e.connectionFormICoeff x m + θ x m) - ∑ m, e.connectionCoeff j i m x * (e.connectionFormICoeff x m + θ x m) =
      ∑ m, e.structureCoeff i j m x * (e.connectionFormICoeff x m + θ x m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← e.connectionCoeff_sub_swap]; ring
  have hs : ∑ k, e.structureCoeff i j k x • ((e.connectionFormICoeff x k + θ x k) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (A x k)) =
      (∑ k, e.structureCoeff i j k x * (e.connectionFormICoeff x k + θ x k)) • P.quaternionMul (imaginaryUnits 0) + ∑ k, e.structureCoeff i j k x • P.infinitesimalAction (A x k) := by
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]
  simp only [curvature, hd]
  simp only [QuaternionicRepresentation.twistedConnection, commutator_smul_quaternionMul_add_infinitesimalAction h, antisymmetrize_apply, hcov]
  rw [hs]
  simp only [fieldStrength, PiLp.toLp_apply, map_sub, map_add, map_sum, map_smul, h.infinitesimalAction_bracket]
  rw [show e.directionalDeriv i (fun y => e.connectionFormICoeff y j + θ y j) x - ∑ m, e.connectionCoeff i j m x * (e.connectionFormICoeff x m + θ x m) -
      (e.directionalDeriv j (fun y => e.connectionFormICoeff y i + θ y i) x - ∑ m, e.connectionCoeff j i m x * (e.connectionFormICoeff x m + θ x m)) =
      e.directionalDeriv i (fun y => e.connectionFormICoeff y j + θ y j) x - e.directionalDeriv j (fun y => e.connectionFormICoeff y i + θ y i) x -
      ∑ m, e.structureCoeff i j m x * (e.connectionFormICoeff x m + θ x m) by rw [← hl]; ring]
  simp only [sub_smul]
  abel

theorem selfDualCurvature_twistedConnection (h : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) {x : RealFourSpace} (hx : x ∈ U)
    (a : Fin 3) : selfDualCurvature e (P.twistedConnection e A θ) x a = P.infinitesimalAction (selfDualFieldStrength e A x a) + e.twistSelfDualCurvature θ x a • P.quaternionMul (imaginaryUnits 0) := by
  fin_cases a <;> simp [selfDualCurvature, selfDualFieldStrength, Frame.twistSelfDualCurvature, selfDualComponents, curvature_twistedConnection h he hA hθ hx, map_add, add_smul] <;> abel

theorem covariantDeriv_add {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {u v : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantDeriv e Γ (fun y => u y + v y) x = covariantDeriv e Γ u x + covariantDeriv e Γ v x := by
  refine PiLp.ext fun i => ?_
  simp only [covariantDeriv_apply, PiLp.add_apply, covariantDerivAlong_add hu hv]

theorem covariantDeriv_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {u : RealFourSpace → W} {x : RealFourSpace} (c : ℝ) : covariantDeriv e Γ (fun y => c • u y) x = c • covariantDeriv e Γ u x := by
  refine PiLp.ext fun i => ?_
  simp only [covariantDeriv_apply, PiLp.smul_apply, covariantDerivAlong_const_smul]

theorem connectionFormJKPart_eq_zero_of_hasParallelComplexStructureOn {e : Frame} {U : Set RealFourSpace} (hK : e.HasParallelComplexStructureOn U) {x : RealFourSpace} (hx : x ∈ U) : e.connectionFormJKPart x = 0 := by
  refine PiLp.ext fun i => ?_
  have h1 := hK x hx i
  have h2 : (e.selfDualConnectionForm x i).re = 0 := by
    have := congrArg (fun p : ℍ => p.re) (e.star_selfDualConnectionForm x i)
    simp at this; linarith
  simp only [Frame.connectionFormJKPart, Frame.connectionFormICoeff, PiLp.toLp_apply, PiLp.zero_apply]
  ext <;> simp [imaginaryUnits, h1.1, h1.2, h2]

theorem twistSelfDualCurvature_scaledComplexGradient (hKC : ParallelComplexStructureIdentities) {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hK : e.HasParallelComplexStructureOn U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) (a : Fin 3) :
    e.twistSelfDualCurvature (e.scaledComplexGradient c f) x a = if a = 0 then -e.scalarCurvature x / 4 - c * divCovariantDeriv e (0 : Connection ℝ) f x else 0 := by
  have hσ : DifferentiableAt ℝ e.connectionFormICoeff x := he.differentiableAt (contDiffOn_connectionFormICoeff he) hx
  have hJ : DifferentiableAt ℝ (fun y => complexStructure (covariantDeriv e (0 : Connection ℝ) f y)) x :=
    he.differentiableAt ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)) hx
  have hθ : DifferentiableAt ℝ (e.scaledComplexGradient c f) x := he.differentiableAt (contDiffOn_scaledComplexGradient c he hf) hx
  have hc : covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient c f y) x =
      covariantDeriv e (Connection.cotangentTensor 0 e) e.connectionFormICoeff x + (-c) • covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => complexStructure (covariantDeriv e (0 : Connection ℝ) f y)) x := by
    rw [covariantDeriv_add hσ hθ]
    exact congrArg _ (covariantDeriv_smul (-c))
  have hd := hKC.selfDualPart_d_complexGrad_eq he hK hf x hx a
  obtain ⟨-, hr, h01, h02, h03⟩ := hKC.curvatureSelfDualBlock_eq he hK x hx
  have hrq : ∀ i j, antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) e.connectionFormICoeff x) i j = (e.selfDualCurvatureQuaternion x i j).imI :=
    fun i j => ((hr i j).2.2).symm
  have i01 := congrArg (fun p : ℍ => p.imI) h01
  have i02 := congrArg (fun p : ℍ => p.imI) h02
  have i03 := congrArg (fun p : ℍ => p.imI) h03
  simp [imaginaryUnits] at i01 i02 i03
  simp only [Frame.twistSelfDualCurvature, hc, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd]
  fin_cases a <;> simp [selfDualComponents, hrq] <;> linarith

end MonopoleEquations.SelfDualCurrentIdentity
