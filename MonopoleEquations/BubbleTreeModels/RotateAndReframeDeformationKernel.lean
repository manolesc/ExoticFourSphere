import MonopoleEquations.BubbleTreeModels.RotateAndReframeFramingChiralKernel
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RotateAndReframe
variable {r s : ℕ}
variable [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact ConstantCurvatureModels]
  [Fact LocalIsometryNaturality] [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance]

theorem cotangentTensorMap_one_one (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) w = w := by
  refine PiLp.ext fun i => ?_
  simp [pullbackTensorMap, piLpCLM, piLpProj, EuclideanSpace.single_apply]

theorem cotangentTensorMap_leftRightMul_star_comp {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    pullbackTensorMap (leftRightMulCLM (star a) (star b)) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
      (pullbackTensorMap (leftRightMulCLM a b) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) w) = w := by
  have H := (Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s)
    (leftRightMulCLM (star a) (star b)) (leftRightMulCLM a b) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
  have hc : leftRightMulCLM a b ∘L leftRightMulCLM (star a) (star b) = 1 := by ext1 y; exact leftRightMulCLM_apply_leftRightMulCLM_star ha hb y
  have h11 : (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) ∘L (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = 1 := by ext1 y; rfl
  rw [← ContinuousLinearMap.comp_apply, H.1, hc, h11, cotangentTensorMap_one_one]

theorem norm_cotangentTensorMap_leftRightMul {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖pullbackTensorMap (leftRightMulCLM a b) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) w‖ = ‖w‖ :=
  ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (norm_leftRightMulCLM_apply ha hb) (fun v => by simp)).1 w

def rotationTransport (h : ℍ) (hh : ‖h‖ = 1) : (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) ≃ₗ[ℝ] (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) where
  toFun α y := pullbackTensorMap (leftRightMulCLM h 1) 1 (α (leftRightMulCLM h 1 y))
  invFun β z := pullbackTensorMap (leftRightMulCLM (star h) (star 1)) 1 (β (leftRightMulCLM (star h) (star 1) z))
  map_add' α β := by funext y; simp only [Pi.add_apply, map_add]
  map_smul' a α := by funext y; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
  left_inv α := by
    funext z; dsimp only
    rw [leftRightMulCLM_apply_leftRightMulCLM_star hh norm_one, cotangentTensorMap_leftRightMul_star_comp hh norm_one]
  right_inv β := by
    funext y; dsimp only
    rw [leftRightMulCLM_star_apply_leftRightMulCLM hh norm_one]
    have := cotangentTensorMap_leftRightMul_star_comp (norm_star_of_norm_eq_one hh) (norm_star_of_norm_eq_one norm_one) (β y)
    simpa only [star_star] using this

theorem rotationTransport_apply (h : ℍ) (hh : ‖h‖ = 1) (α : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (y : RealFourSpace) :
    rotationTransport h hh α y = pullbackTensorMap (leftRightMulCLM h 1) 1 (α (leftRightMulCLM h 1 y)) := rfl

theorem codiffSelfDualOperator_rotationTransport {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s)
    {α : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hα : ContDiff ℝ ∞ α) (x : RealFourSpace) :
    codiffSelfDualOperator Frame.flat (adjointConnection (v.rotateAndReframe h c).potential) (rotationTransport h hh α) x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction 1 ∘L orthogonalSumFst _ _) (selfDualTensorMap (star h) (InfinitesimalGaugeAlgebra.adjointAction 1) ∘L orthogonalSumSnd _ _)
        (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) α (leftRightMulCLM h 1 x)) := by
  have T := isTransition_leftRightMul (r := r) (s := s) (c := 1) hh norm_one (one_mem _)
  have hA' : ∀ y ∈ (univ : Set RealFourSpace), (v.rotateAndReframe h c).potential y =
      transitionPotential Frame.flat (leftRightMulCLM h 1) (fun _ => ((star h, star 1, 1) : SpinGaugeMonoid r s)) v.potential y :=
    fun y _ => congrFun (pullback_leftMul_eq_transform v.potential h) y
  have par := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (P := zeroRepresentation r s) zeroRepresentation_isQuaternionicUnitary T hA').2.2
  have par2 := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap T.isLocalIsometry par).1
  have cv := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (u := rotationTransport h hh α) T.isLocalIsometry par2 (contDiffOn_adjointConnection_coeff hv.contDiff_potential) hα.contDiffOn
    (fun y _ => by
      show pullbackTensorMap (leftRightMulCLM h 1) 1 (α (leftRightMulCLM h 1 y)) =
        pullbackTensorMap (leftRightMulCLM (star (star h)) (star (star (1 : ℍ)))) (InfinitesimalGaugeAlgebra.adjointAction 1) (α (leftRightMulCLM h 1 y))
      rw [star_star, star_star, adjointAction_one]) x (mem_univ x)).1
  have D := ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (p := star h) (q := star 1)
    (InfinitesimalGaugeAlgebra.adjointAction 1) (norm_star_of_norm_eq_one hh) (by simp)).1
  have D' := congrArg (fun F => F (covariantDeriv Frame.flat ((adjointConnection v.potential).cotangentTensor Frame.flat) α (leftRightMulCLM h 1 x))) D
  simp only [ContinuousLinearMap.comp_apply] at D'
  calc codiffSelfDualOperator Frame.flat (adjointConnection (v.rotateAndReframe h c).potential) (rotationTransport h hh α) x
      = principalSymbol (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s)) (covariantDeriv Frame.flat ((adjointConnection (v.rotateAndReframe h c).potential).cotangentTensor Frame.flat) (rotationTransport h hh α) x) :=
        firstOrderOperator_eq_principalSymbol_covariantDeriv _ _ _ _ _
    _ = principalSymbol (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s)) (pullbackTensorMap (leftRightMulCLM (star (star h)) (star (star (1 : ℍ))))
          (pullbackTensorMap (leftRightMulCLM (star (star h)) (star (star (1 : ℍ)))) (InfinitesimalGaugeAlgebra.adjointAction 1))
          (covariantDeriv Frame.flat ((adjointConnection v.potential).cotangentTensor Frame.flat) α (leftRightMulCLM h 1 x))) := by rw [cv]; rfl
    _ = _ := D'
    _ = _ := by rw [← firstOrderOperator_eq_principalSymbol_covariantDeriv]; rfl

theorem orthogonalSumProd_adjointAction_eq_zero_iff {h : ℍ} (hh : ‖h‖ = 1) (w : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) :
    orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction 1 ∘L orthogonalSumFst _ _) (selfDualTensorMap (star h) (InfinitesimalGaugeAlgebra.adjointAction 1) ∘L orthogonalSumSnd _ _) w = 0 ↔ w = 0 := by
  constructor
  · intro H
    have h1 : InfinitesimalGaugeAlgebra.adjointAction 1 w.fst = 0 := by
      have := congrArg (fun z : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) => z.fst) H
      exact this
    have h2 : selfDualTensorMap (star h) (InfinitesimalGaugeAlgebra.adjointAction 1) w.snd = 0 := by
      have := congrArg (fun z : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) => z.snd) H
      exact this
    rw [adjointAction_one] at h1
    have hn := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s) (star h) 1
      (InfinitesimalGaugeAlgebra.adjointAction 1) 1).2.2.2 (norm_star_of_norm_eq_one hh) (fun v => by rw [adjointAction_one]; rfl) w.snd
    rw [h2, norm_zero] at hn
    have h2' : w.snd = 0 := norm_eq_zero.1 hn.symm
    have hw : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
    rw [show w.fst = 0 from h1, h2', norm_zero] at hw
    simpa using hw
  · rintro rfl; exact map_zero _

theorem mem_deformationKernel_iff_rotationTransport_mem {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s)
    (α : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) : α ∈ v.codiffSelfDualL2Kernel ↔ rotationTransport h hh α ∈ (v.rotateAndReframe h c).codiffSelfDualL2Kernel := by
  have hnorm : (fun y => ‖rotationTransport h hh α y‖ ^ 2) = fun y => (fun z => ‖α z‖ ^ 2) (leftRightMulCLM h 1 y) := by
    funext y; rw [rotationTransport_apply, norm_cotangentTensorMap_leftRightMul hh norm_one]
  constructor
  · rintro ⟨hs, hD, hI⟩
    have hc : ContDiff ℝ ∞ (rotationTransport h hh α) :=
      (pullbackTensorMap (leftRightMulCLM h 1) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)).contDiff.comp (hs.comp (leftRightMulCLM h 1).contDiff)
    refine ⟨hc, fun y => ?_, ?_⟩
    · rw [codiffSelfDualOperator_rotationTransport hv hh c hs, hD, map_zero]
    · rw [hnorm]; exact (integrable_leftMul_comp_iff hh (fun z => ‖α z‖ ^ 2)).2 hI
  · rintro ⟨hs, hD, hI⟩
    have he : α = (rotationTransport h hh).symm (rotationTransport h hh α) := ((rotationTransport h hh).symm_apply_apply α).symm
    have hs' : ContDiff ℝ ∞ α := by
      rw [he]
      exact (pullbackTensorMap (leftRightMulCLM (star h) (star 1)) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)).contDiff.comp
        (hs.comp (leftRightMulCLM (star h) (star 1)).contDiff)
    refine ⟨hs', fun z => ?_, ?_⟩
    · have H := hD (leftRightMulCLM (star h) (star 1) z)
      rw [codiffSelfDualOperator_rotationTransport hv hh c hs', leftRightMulCLM_apply_leftRightMulCLM_star hh norm_one, orthogonalSumProd_adjointAction_eq_zero_iff hh] at H
      exact H
    · rw [hnorm] at hI; exact (integrable_leftMul_comp_iff hh (fun z => ‖α z‖ ^ 2)).1 hI

theorem deformationKernelDim_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s) :
    (v.rotateAndReframe h c).codiffSelfDualKernelDim = v.codiffSelfDualKernelDim := by
  have hset : (v.rotateAndReframe h c).codiffSelfDualL2Kernel = (rotationTransport h hh) '' v.codiffSelfDualL2Kernel := by
    ext β; constructor
    · intro hβ
      refine ⟨(rotationTransport h hh).symm β, (mem_deformationKernel_iff_rotationTransport_mem hv hh c _).2 ?_, (rotationTransport h hh).apply_symm_apply β⟩
      rw [(rotationTransport h hh).apply_symm_apply β]; exact hβ
    · rintro ⟨α, hα, rfl⟩; exact (mem_deformationKernel_iff_rotationTransport_mem hv hh c α).1 hα
  unfold TwoChartConnection.codiffSelfDualKernelDim
  rw [hset, ← LinearEquiv.finrank_map_eq (rotationTransport h hh) (Submodule.span ℝ v.codiffSelfDualL2Kernel), Submodule.map_span]
  rfl

end RotateAndReframe
end MonopoleEquations
