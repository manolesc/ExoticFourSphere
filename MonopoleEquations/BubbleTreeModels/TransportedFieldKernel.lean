import MonopoleEquations.BubbleTreeModels.TransportedFieldIntegrals
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set Module
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem chiralOperatorAdjoint_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (c : ℝ) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e A (fun y => c • Φ y) x = c • P.chiralOperatorAdjoint e A Φ x := by
  have : (fun y => c • Φ y) = c • Φ := rfl
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, Pi.neg_apply, this, fderiv_const_smul_field,
    ContinuousLinearMap.smul_apply, Pi.smul_apply, Finset.smul_sum, smul_neg]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [ContinuousLinearMap.map_smul (P.negativeSpinorConnection e A x i), ← smul_add, map_smul]

theorem cotangentTensorMap_smul_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : ℝ)
    (O : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    pullbackTensorMap (c • O) (ContinuousLinearMap.id ℝ W) a = c • pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a := by
  ext i
  simp [pullbackTensorMap, Finset.smul_sum, smul_smul]

theorem inv_smul_gaugeTransform_eq_conformalRescale {l : ℝ} (hl : 0 < l) (u : RealFourSpace → GaugeAmbientAlgebra r s) (B : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace →L[ℝ] RealFourSpace) :
    (fun y => l⁻¹ • gaugeTransform Frame.flat u (pullbackPotential B ψ fun _ => l • O) y) =
      gaugeTransform (Frame.flat.conformalRescale fun _ => l⁻¹) u (pullbackPotential B ψ fun _ => O) := by
  funext y
  ext i
  simp only [gaugeTransform, pullbackPotential, cotangentTensorMap_smul_id, Frame.directionalDeriv, Frame.basisVector, Frame.conformalRescale, Frame.flat, PiLp.smul_apply,
    map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul,
    inv_mul_cancel₀ hl.ne', one_smul, smul_mul_assoc]

variable [Fact LeftRightMulIsDoubleCover]

def liftedTransition (w : SimilarityData) (u : RealFourSpace → GaugeAmbientAlgebra r s) : RealFourSpace → SpinGaugeMonoid r s := fun x => (star w.2.2, 1, u x)

theorem isTransition_similarityMap [Fact MetricConformalChange] {w : SimilarityData} (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u univ) :
    IsTransition (Frame.flat.conformalRescale fun _ => w.2.1⁻¹) univ Frame.flat univ (similarityMap w) (liftedTransition w u) where
  isLocalIsometry :=
    { source_smoothOn := (Fact.out : MetricConformalChange).isSmoothOn_conformalRescale flat_isSmoothOn_univ contDiffOn_const (fun _ _ => inv_pos.2 hw.1)
      target_smoothOn := flat_isSmoothOn_univ
      contDiffOn := (contDiff_similarityMap w).contDiffOn
      mapsTo := mapsTo_univ _ _
      norm_frameChange_apply := fun x _ v => by simp [SpinGaugeMonoid.frameChange, liftedTransition, norm_leftRightMulCLM_one_apply hw.2]
      fderiv_comp_frame_eq := fun x _ => by
        ext1 v
        rw [(hasFDerivAt_similarityMap w x).fderiv]
        simp [SpinGaugeMonoid.frameChange, liftedTransition, Frame.conformalRescale, Frame.flat, linearPart_apply, smul_smul, inv_mul_cancel₀ hw.1.ne'] }
  contDiffOn := (contDiff_const.prodMk (contDiff_const.prodMk (contDiffOn_univ.1 hu.contDiffOn))).contDiffOn
  mem_unitary := fun x _ => by
    have hu' := hu.mem_unitary x (mem_univ x)
    rw [Unitary.mem_iff] at hu' ⊢
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp [liftedTransition, quaternion_mul_star_self_of_norm_eq_one hw.2, quaternion_star_mul_self_of_norm_eq_one hw.2, hu'.1, hu'.2]

theorem transportedField_mem_chiralAdjointL2Kernel [Fact FieldEquationTransitionCovariance] [Fact GaugeConformalChange] [Fact MetricConformalChange] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {a b : TwoChartConnection r s} (hb : b.IsSmoothAntiSelfDual) {w : SimilarityData} (hw : IsSimilarity w) {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u univ)
    (hA : ∀ y, a.potential y = gaugeTransform Frame.flat u (similarityPullback b.potential w) y) {ψ : RealFourSpace → V} (hψ : ψ ∈ b.chiralAdjointL2Kernel P) :
    transportedField P w u ψ ∈ a.chiralAdjointL2Kernel P := by
  obtain ⟨hψs, hψD, hψI⟩ := hψ
  refine ⟨contDiff_transportedField hP w hu hψs, ?_, integrable_norm_sq_transportedField hP hw hu hψI⟩
  intro x
  have hl := hw.1
  have hT := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := transitionPotential (Frame.flat.conformalRescale fun _ => w.2.1⁻¹) (similarityMap w) (liftedTransition w u) b.potential)
    (Φ := fun x => P.groupAction (u x) (ψ (similarityMap w x))) hP (isTransition_similarityMap hw hu) hb.contDiff_potential.contDiffOn
    hψs.contDiffOn (fun x _ => rfl)).2 (fun x _ => by simp [QuaternionicRepresentation.negativeAction, liftedTransition, hP.quaternionMul_one]) x (mem_univ x)
  rw [hψD, map_zero] at hT
  have hC := ((Fact.out : GaugeConformalChange).chiralOperator_conformalRescale (P := P) (e := Frame.flat) (U := univ)
    (φ := fun _ => w.2.1⁻¹) (A := a.potential) (Φ := transportedField P w u ψ) hP flat_isSmoothOn_univ contDiffOn_const
    (fun _ _ => inv_pos.2 hl) x (mem_univ x)
    ((contDiff_transportedField hP w hu hψs).differentiable (by simp) x)).2
  have hg : SpinGaugeMonoid.gaugePart (liftedTransition w u) = u := rfl
  have hO : SpinGaugeMonoid.frameChange (liftedTransition w u) = fun _ => leftRightMulCLM w.2.2 1 := by funext x; simp [SpinGaugeMonoid.frameChange, liftedTransition]
  have hA' : (fun y => w.2.1⁻¹ • a.potential y) = transitionPotential (Frame.flat.conformalRescale fun _ => w.2.1⁻¹) (similarityMap w) (liftedTransition w u) b.potential := by
    have : (fun y => w.2.1⁻¹ • a.potential y) = fun y => w.2.1⁻¹ • gaugeTransform Frame.flat u
        (pullbackPotential b.potential (similarityMap w) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) y := by
      funext y; rw [hA y]; rfl
    rw [this, inv_smul_gaugeTransform_eq_conformalRescale hl, transitionPotential, hg, hO]
  have hΦ' : (fun y => w.2.1⁻¹ ^ (3 / 2 : ℝ) • transportedField P w u ψ y) =
      fun y => (w.2.1⁻¹ ^ (3 / 2 : ℝ) * w.2.1 ^ 2) • P.groupAction (u y) (ψ (similarityMap w y)) := by
    funext y; simp [transportedField, smul_smul]
  rw [hA', hΦ', chiralOperatorAdjoint_smul, hT, smul_zero] at hC
  exact (smul_eq_zero.1 hC.symm).resolve_left (Real.rpow_pos_of_pos (inv_pos.2 hl) _).ne'

end TreeAutomorphismFiniteness
end MonopoleEquations
