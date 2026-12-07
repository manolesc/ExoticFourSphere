import MonopoleEquations.BubbleTreeModels.RotateAndReframeUnitQuaternionIsometry
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RotateAndReframe
variable {r s : ℕ}
variable [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] [Fact ConstantCurvatureModels]
  [Fact LocalIsometryNaturality]

theorem selfDualTensorMap_one_one : selfDualTensorMap (1 : ℍ) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = 1 :=
  ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s) 1 1 1 1).2.1

theorem fieldStrength_pullbackPotential_leftMul {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {h : ℍ} (hh : ‖h‖ = 1) (x : RealFourSpace) :
    antiSelfDualFieldStrength Frame.flat (pullbackPotential A (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) x = antiSelfDualFieldStrength Frame.flat A (leftRightMulCLM h 1 x) ∧
    selfDualFieldStrength Frame.flat (pullbackPotential A (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) x =
      selfDualTensorMap (star h) 1 (selfDualFieldStrength Frame.flat A (leftRightMulCLM h 1 x)) := by
  have T := isTransition_leftRightMul (r := r) (s := s) (c := 1) hh norm_one (one_mem _)
  have E := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition T hA.contDiffOn (fun y _ => congrFun (pullback_leftMul_eq_transform A h) y) x (mem_univ x)
  simp only [SpinGaugeMonoid.gaugePart, star_one, adjointAction_one] at E
  refine ⟨?_, E.2.1⟩
  rw [E.2.2.1, selfDualTensorMap_one_one]; rfl

theorem toQuaternion_injective : Function.Injective toQuaternion := fun a b hab => by
  rw [← (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.1 a, hab, (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.1]

theorem quaternionNegInv_leftMul_apply {h : ℍ} (hh : ‖h‖ = 1) (y : RealFourSpace) : quaternionNegInv (leftRightMulCLM h 1 y) = leftRightMulCLM 1 h (quaternionNegInv y) := by
  have M := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion
  have hinv : h⁻¹ = star h := inv_eq_of_mul_eq_one_right (mul_star_self_of_norm_eq_one hh)
  apply toQuaternion_injective
  simp only [quaternionNegInv, M.1, M.2.2.2.1, one_mul, star_one, mul_one, mul_inv_rev, hinv, neg_mul]

theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv ({0}ᶜ : Set RealFourSpace) :=
  ((Fact.out : ConstantCurvatureModels).isTransition_inversion (r := 0) (s := 0) (g := fun _ => 1) contDiffOn_const
    (fun _ _ => one_mem _)).isLocalIsometry.contDiffOn

theorem differentiableAt_quaternionNegInv {z : RealFourSpace} (hz : z ≠ 0) : DifferentiableAt ℝ quaternionNegInv z :=
  (contDiffOn_quaternionNegInv.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)

theorem leftMul_apply_ne_zero {h : ℍ} (hh : ‖h‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) : leftRightMulCLM h 1 y ≠ 0 := by
  intro h0; apply hy; rw [← norm_eq_zero, ← norm_leftRightMulCLM_apply hh norm_one y, h0, norm_zero]

theorem fderiv_quaternionNegInv_comp_leftMul {h : ℍ} (hh : ‖h‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) :
    fderiv ℝ quaternionNegInv (leftRightMulCLM h 1 y) ∘L leftRightMulCLM h 1 = leftRightMulCLM 1 h ∘L fderiv ℝ quaternionNegInv y := by
  have h1 : HasFDerivAt (quaternionNegInv ∘ leftRightMulCLM h 1) (fderiv ℝ quaternionNegInv (leftRightMulCLM h 1 y) ∘L leftRightMulCLM h 1) y :=
    (differentiableAt_quaternionNegInv (leftMul_apply_ne_zero hh hy)).hasFDerivAt.comp y (leftRightMulCLM h 1).hasFDerivAt
  have h2 : HasFDerivAt (leftRightMulCLM 1 h ∘ quaternionNegInv) (leftRightMulCLM 1 h ∘L fderiv ℝ quaternionNegInv y) y :=
    (leftRightMulCLM 1 h).hasFDerivAt.comp y (differentiableAt_quaternionNegInv hy).hasFDerivAt
  have he : (quaternionNegInv ∘ leftRightMulCLM h 1) = (leftRightMulCLM 1 h ∘ quaternionNegInv) := funext fun z => quaternionNegInv_leftMul_apply hh z
  rw [he] at h1
  exact h1.unique h2

theorem unitOn_clutchingMap_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) {c : GaugeAmbientAlgebra r s}
    (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) : IsSmoothUnitaryOn (v.rotateAndReframe h c).clutchingMap ({0}ᶜ : Set RealFourSpace) :=
  ⟨(hv.isClutchingMap.1.comp (leftRightMulCLM h 1).contDiff.contDiffOn fun y hy => leftMul_apply_ne_zero hh hy).mul contDiffOn_const,
    fun y hy => mul_mem (hv.isClutchingMap.2 _ (leftMul_apply_ne_zero hh hy)) (Unitary.star_mem hc)⟩

theorem potential_rotateAndReframe_eq_gaugeTransform {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) {c : GaugeAmbientAlgebra r s}
    (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) {y : RealFourSpace} (hy : y ≠ 0) :
    (v.rotateAndReframe h c).potential y = gaugeTransform Frame.flat (v.rotateAndReframe h c).clutchingMap
      (pullbackPotential (v.rotateAndReframe h c).potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y := by
  have PC := (Fact.out : FieldStrengthPullbackNaturality)
  have hflat : Frame.flat.IsSmoothOn ({0}ᶜ : Set RealFourSpace) := flat_isSmoothOn _ isOpen_compl_singleton
  have hLsm : ContDiffOn ℝ ∞ (leftRightMulCLM h 1) ({0}ᶜ : Set RealFourSpace) := (leftRightMulCLM h 1).contDiff.contDiffOn
  have hLmaps : MapsTo (leftRightMulCLM h 1) ({0}ᶜ : Set RealFourSpace) {0}ᶜ := fun y hy => leftMul_apply_ne_zero hh hy
  have hfdq : ∀ x ∈ ({0}ᶜ : Set RealFourSpace),
      fderiv ℝ quaternionNegInv x ∘L Frame.flat x = Frame.flat (quaternionNegInv x) ∘L fderiv ℝ quaternionNegInv x :=
    fun x _ => by ext1 w; rfl
  have hfdL : ∀ (a b : ℍ) (U : Set RealFourSpace), ∀ x ∈ U,
      fderiv ℝ (leftRightMulCLM a b) x ∘L Frame.flat x = Frame.flat (leftRightMulCLM a b x) ∘L (fun _ => leftRightMulCLM a b) x :=
    fun a b U x _ => by rw [ContinuousLinearMap.fderiv]; ext1 w; rfl
  set X := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv) with hX
  set Y := pullbackPotential v.potentialAtInfinity (leftRightMulCLM 1 h) (fun _ => leftRightMulCLM 1 h) with hY
  set Z := pullbackPotential Y quaternionNegInv (fderiv ℝ quaternionNegInv) with hZ
  have hXsm : ContDiffOn ℝ ∞ X {0}ᶜ :=
    (PC r s _ _ _ _ _ _ v.potentialAtInfinity hflat flat_isSmoothOn_univ contDiffOn_quaternionNegInv (mapsTo_univ _ _) hfdq hv.contDiff_potentialAtInfinity.contDiffOn).1
  have hYsm : ContDiffOn ℝ ∞ Y univ :=
    (PC r s Frame.flat Frame.flat univ univ (leftRightMulCLM 1 h) (fun _ => leftRightMulCLM 1 h) v.potentialAtInfinity flat_isSmoothOn_univ flat_isSmoothOn_univ
      (leftRightMulCLM 1 h).contDiff.contDiffOn (mapsTo_univ _ _) (hfdL 1 h univ) hv.contDiff_potentialAtInfinity.contDiffOn).1
  have hZsm : ContDiffOn ℝ ∞ Z {0}ᶜ :=
    (PC r s _ _ _ _ quaternionNegInv (fderiv ℝ quaternionNegInv) Y hflat flat_isSmoothOn_univ contDiffOn_quaternionNegInv (mapsTo_univ _ _) hfdq hYsm).1
  have L1 : (v.rotateAndReframe h c).potential y = pullbackPotential (gaugeTransform Frame.flat v.clutchingMap X) (leftRightMulCLM h 1) (fun _ => leftRightMulCLM h 1) y := by
    show pullbackPotential v.potential (leftRightMulCLM h 1) (fun _ => leftRightMulCLM h 1) y = _
    simp only [pullbackPotential]; rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ (leftMul_apply_ne_zero hh hy)]
  have L2 := (PC r s _ _ _ _ (leftRightMulCLM h 1) (fun _ => leftRightMulCLM h 1) X hflat hflat hLsm hLmaps
    (hfdL h 1 _) hXsm).2.2.2 v.clutchingMap hv.isClutchingMap.1 hy
  have key : ∀ (O O' : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)),
      pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (pullbackTensorMap O' (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) w) =
      pullbackTensorMap (O' ∘L O) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s) ∘L ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) w :=
    fun O O' w => by
      have H := (Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s) O O'
        (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))
      rw [← ContinuousLinearMap.comp_apply, H.1]
  have L3 : pullbackPotential X (leftRightMulCLM h 1) (fun _ => leftRightMulCLM h 1) y = Z y := by
    simp only [hX, hZ, hY, pullbackPotential]
    rw [quaternionNegInv_leftMul_apply hh, key, key, fderiv_quaternionNegInv_comp_leftMul hh hy]
  have R1 : pullbackPotential (gaugeTransform Frame.flat (fun _ => c) Y) quaternionNegInv (fderiv ℝ quaternionNegInv) y =
      gaugeTransform Frame.flat (fun _ => c) Z y :=
    (PC r s _ _ _ _ quaternionNegInv (fderiv ℝ quaternionNegInv) Y hflat flat_isSmoothOn_univ contDiffOn_quaternionNegInv (mapsTo_univ _ _) hfdq hYsm).2.2.2
      (fun _ => c) contDiffOn_const hy
  have hUc : IsSmoothUnitaryOn (fun _ : RealFourSpace => c) ({0}ᶜ : Set RealFourSpace) := ⟨contDiffOn_const, fun _ _ => hc⟩
  have R2 := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ Z (fun _ => c) hflat hZsm hUc).2.2.2.1
    (v.rotateAndReframe h c).clutchingMap (unitOn_clutchingMap_rotateAndReframe hv hh hc) hy
  have hgc : (fun x => (v.rotateAndReframe h c).clutchingMap x * c) = fun x => v.clutchingMap (leftRightMulCLM h 1 x) := by
    funext x
    show v.clutchingMap (leftRightMulCLM h 1 x) * star c * c = _
    rw [mul_assoc, Unitary.star_mul_self_of_mem hc, mul_one]
  rw [L1, L2, gaugeTransform_apply_congr _ _ L3]
  show _ = gaugeTransform Frame.flat (v.rotateAndReframe h c).clutchingMap
    (pullbackPotential (gaugeTransform Frame.flat (fun _ => c) Y) quaternionNegInv (fderiv ℝ quaternionNegInv)) y
  rw [gaugeTransform_apply_congr _ _ R1, R2, hgc]
  rfl

theorem rotateAndReframe_isSmoothAntiSelfDual {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) {c : GaugeAmbientAlgebra r s}
    (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) : (v.rotateAndReframe h c).IsSmoothAntiSelfDual := by
  have TL := isTransition_leftRightMul (r := r) (s := s) (c := 1) hh norm_one (one_mem _)
  have TR := isTransition_leftRightMul (r := r) (s := s) (c := c) norm_one hh hc
  refine ⟨⟨(unitOn_clutchingMap_rotateAndReframe hv hh hc).contDiffOn, fun y hy => (unitOn_clutchingMap_rotateAndReframe hv hh hc).mem_unitary y hy⟩, ?_, ?_,
    fun y hy => potential_rotateAndReframe_eq_gaugeTransform hv hh hc hy, ?_⟩
  · show ContDiff ℝ ∞ (pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1)
    rw [pullback_leftMul_eq_transform, ← contDiffOn_univ]; exact (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential TL hv.contDiff_potential.contDiffOn
  · show ContDiff ℝ ∞ (gaugeTransform Frame.flat (fun _ => c) (pullbackPotential v.potentialAtInfinity (leftRightMulCLM 1 h) fun _ => leftRightMulCLM 1 h))
    rw [gaugeTransform_const_pullbackPotential_rightMul, ← contDiffOn_univ]; exact (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential TR hv.contDiff_potentialAtInfinity.contDiffOn
  · intro y
    show selfDualFieldStrength Frame.flat (pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) y = 0
    rw [(fieldStrength_pullbackPotential_leftMul hv.contDiff_potential hh y).2, hv.selfDualFieldStrength_eq_zero]; exact map_zero _

theorem energyDensity_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s) (y : RealFourSpace) :
    (v.rotateAndReframe h c).energyDensity y = v.energyDensity (leftRightMulCLM h 1 y) := by
  show antiSelfDualEnergyDensity Frame.flat (pullbackPotential v.potential (leftRightMulCLM h 1) fun _ => leftRightMulCLM h 1) y = antiSelfDualEnergyDensity Frame.flat v.potential _
  simp only [antiSelfDualEnergyDensity, (fieldStrength_pullbackPotential_leftMul hv.contDiff_potential hh y).1]

theorem integral_leftMul_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℍ} (hh : ‖h‖ = 1) (f : RealFourSpace → F) :
    ∫ y, f (leftRightMulCLM h 1 y) = ∫ y, f y := by
  have := (leftRightMulLinearIsometryEquiv h 1 hh norm_one).measurePreserving.integral_comp
    (leftRightMulLinearIsometryEquiv h 1 hh norm_one).toHomeomorph.measurableEmbedding f
  simpa using this

theorem mass_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s) :
    (v.rotateAndReframe h c).energy = v.energy := by
  simp only [TwoChartConnection.energy]
  rw [show (v.rotateAndReframe h c).energyDensity = fun y => v.energyDensity (leftRightMulCLM h 1 y) from funext (energyDensity_rotateAndReframe hv hh c)]
  exact integral_leftMul_comp hh _

theorem isCentred_rotateAndReframe {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h : ℍ} (hh : ‖h‖ = 1) (c : GaugeAmbientAlgebra r s) (hC : v.IsCentred) :
    (v.rotateAndReframe h c).IsCentred := by
  have hen : (v.rotateAndReframe h c).energyDensity = fun y => v.energyDensity (leftRightMulCLM h 1 y) := funext (energyDensity_rotateAndReframe hv hh c)
  obtain ⟨h1, h2⟩ := hC
  refine ⟨?_, ?_⟩
  · rw [hen]
    have e2 := LinearIsometry.integral_comp_comm (μ := (volume : Measure RealFourSpace))
      (leftRightMulLinearIsometryEquiv h 1 hh norm_one).symm.toLinearIsometry (fun z => v.energyDensity z • z)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at e2
    calc (∫ y, v.energyDensity (leftRightMulCLM h 1 y) • y)
        = ∫ y, (fun z => (leftRightMulLinearIsometryEquiv h 1 hh norm_one).symm (v.energyDensity z • z)) (leftRightMulCLM h 1 y) := by
          congr 1; funext y; dsimp only
          rw [LinearIsometryEquiv.map_smul, leftRightMulLinearIsometryEquiv_symm_apply, leftRightMulCLM_star_apply_leftRightMulCLM hh norm_one]
      _ = ∫ z, (leftRightMulLinearIsometryEquiv h 1 hh norm_one).symm (v.energyDensity z • z) := integral_leftMul_comp hh (fun z => (leftRightMulLinearIsometryEquiv h 1 hh norm_one).symm (v.energyDensity z • z))
      _ = 0 := by rw [e2, h1, map_zero]
  · rw [mass_rotateAndReframe hv hh c, hen]
    calc (∫ y, v.energyDensity (leftRightMulCLM h 1 y) * ‖y‖ ^ 2)
        = ∫ y, (fun z => v.energyDensity z * ‖z‖ ^ 2) (leftRightMulCLM h 1 y) := by
          congr 1; funext y; dsimp only; rw [norm_leftRightMulCLM_apply hh norm_one]
      _ = ∫ z, v.energyDensity z * ‖z‖ ^ 2 := integral_leftMul_comp hh (fun z => v.energyDensity z * ‖z‖ ^ 2)
      _ = v.energy := h2

end RotateAndReframe
end MonopoleEquations
