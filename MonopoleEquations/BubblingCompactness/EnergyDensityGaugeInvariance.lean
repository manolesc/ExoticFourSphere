import MonopoleEquations.BubblingCompactness.EnergyDensityIntegrability
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyDensity
variable {r s : ℕ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem contDiffOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => star (g x)) U :=
  show ContDiffOn ℝ ∞ (fun x => starCLM (g x)) U from starCLM.contDiff.comp_contDiffOn hg

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨contDiffOn_star hg.contDiffOn, fun y hy => Unitary.star_mem (hg.mem_unitary y hy)⟩

theorem gaugeTransform_apply_congr (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A A' : GaugePotential r s) (x : RealFourSpace) (hx : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  unfold gaugeTransform; rw [hx]

theorem isTransition_and_transitionPotential_eq_gaugeTransform (g : RealFourSpace → GaugeAmbientAlgebra r s) (ug : IsSmoothUnitaryOn g univ) :
    IsTransition Frame.flat univ Frame.flat univ id (fun x => ((1 : ℍ), (1 : ℍ), g x)) ∧
      ∀ A : GaugePotential r s, transitionPotential Frame.flat id (fun x => ((1 : ℍ), (1 : ℍ), g x)) A = gaugeTransform Frame.flat g A :=
  (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition (Frame.isSmoothOn_flat isOpen_univ) ug.contDiffOn (fun x hx => ug.mem_unitary x hx)

theorem cotangentTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap 1 L w i = L (w i) := by
  simp [pullbackTensorMap]

theorem norm_cotangentTensorMap_one {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W') (hL : ∀ ξ, ‖L ξ‖ = ‖ξ‖)
    (w : CotangentTensor W) : ‖pullbackTensorMap 1 L w‖ = ‖w‖ := by
  have h2 : ‖pullbackTensorMap 1 L w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := cotangentTensorMap_one_apply L w i
    simp only at this ⊢
    rw [this, hL]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem firstOrderOperator_eq_principalSymbol_covariantDeriv {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol, covariantDeriv]

variable (v : TwoChartConnection r s)

theorem isSmoothAntiSelfDual_gaugeTransform (h : v.IsSmoothAntiSelfDual) (h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s) (u0 : IsSmoothUnitaryOn h0 univ) (u1 : IsSmoothUnitaryOn h1 univ) :
    (TwoChartConnection.mk (fun y => h0 y * v.clutchingMap y * star (h1 (quaternionNegInv y))) (gaugeTransform Frame.flat h0 v.potential)
      (gaugeTransform Frame.flat h1 v.potentialAtInfinity)).IsSmoothAntiSelfDual := by
  have GC := (Fact.out : CurvatureGaugeCovariant)
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have fl := Frame.isSmoothOn_flat hU
  have flu := Frame.isSmoothOn_flat isOpen_univ
  have hq := (quaternionNegInv_involutive_norm_contDiffOn).2
  have uk : IsSmoothUnitaryOn (fun y => h1 (quaternionNegInv y)) {0}ᶜ :=
    ⟨(contDiffOn_univ.1 u1.contDiffOn).comp_contDiffOn hq, fun y _ => u1.mem_unitary _ trivial⟩
  have usk : IsSmoothUnitaryOn (fun y => star (h1 (quaternionNegInv y))) {0}ᶜ := isSmoothUnitaryOn_star uk
  have ug : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ := ⟨h.isClutchingMap.1, fun y hy => h.isClutchingMap.2 y hy⟩
  have u0' : IsSmoothUnitaryOn h0 {0}ᶜ := ⟨u0.contDiffOn.mono (subset_univ _), fun y _ => u0.mem_unitary y trivial⟩
  have um : IsSmoothUnitaryOn (fun y => h0 y * v.clutchingMap y) {0}ᶜ :=
    ⟨u0'.contDiffOn.mul ug.contDiffOn, fun y hy => mul_mem (u0'.mem_unitary y hy) (ug.mem_unitary y hy)⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact um.contDiffOn.mul usk.contDiffOn
  · intro y hy; exact mul_mem (um.mem_unitary y hy) (usk.mem_unitary y hy)
  · exact contDiffOn_univ.1 (GC r s Frame.flat univ v.potential h0 flu h.contDiff_potential.contDiffOn u0).1
  · exact contDiffOn_univ.1 (GC r s Frame.flat univ v.potentialAtInfinity h1 flu h.contDiff_potentialAtInfinity.contDiffOn u1).1
  · intro y hy
    have hP : ContDiffOn ℝ ∞ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := contDiffOn_pullbackPotentialAtInfinity v h
    have PC := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ univ quaternionNegInv (fderiv ℝ quaternionNegInv) v.potentialAtInfinity
      fl flu hq (mapsTo_univ _ _) (fun x _ => by simp [Frame.flat]) h.contDiff_potentialAtInfinity.contDiffOn
    have e1 : pullbackPotential (gaugeTransform Frame.flat h1 v.potentialAtInfinity) quaternionNegInv (fderiv ℝ quaternionNegInv) y =
        gaugeTransform Frame.flat (fun y => h1 (quaternionNegInv y)) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y :=
      PC.2.2.2 h1 u1.contDiffOn hy
    have GK := GC r s Frame.flat {0}ᶜ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) (fun y => h1 (quaternionNegInv y)) fl hP uk
    have GS := GC r s Frame.flat {0}ᶜ
      (gaugeTransform Frame.flat (fun y => h1 (quaternionNegInv y)) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)))
      (fun y => star (h1 (quaternionNegInv y))) fl GK.1 usk
    have GP := GC r s Frame.flat {0}ᶜ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) v.clutchingMap fl hP ug
    show gaugeTransform Frame.flat h0 v.potential y = gaugeTransform Frame.flat (fun y => h0 y * v.clutchingMap y * star (h1 (quaternionNegInv y)))
      (pullbackPotential (gaugeTransform Frame.flat h1 v.potentialAtInfinity) quaternionNegInv (fderiv ℝ quaternionNegInv)) y
    rw [gaugeTransform_apply_congr _ _ _ _ y e1]
    calc gaugeTransform Frame.flat h0 v.potential y
        = gaugeTransform Frame.flat h0 (gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv))) y :=
          gaugeTransform_apply_congr _ _ _ _ y (h.potential_eq_gaugeTransform_pullback_of_ne_zero y hy)
      _ = gaugeTransform Frame.flat (fun x => h0 x * v.clutchingMap x) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y :=
          GP.2.2.2.1 h0 u0' hy
      _ = gaugeTransform Frame.flat (fun x => h0 x * v.clutchingMap x) (gaugeTransform Frame.flat (fun y => star (h1 (quaternionNegInv y)))
            (gaugeTransform Frame.flat (fun y => h1 (quaternionNegInv y)) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)))) y :=
          gaugeTransform_apply_congr _ _ _ _ y (GK.2.2.2.2.1 hy).symm
      _ = _ := GS.2.2.2.1 _ um hy
  · intro y
    obtain ⟨TR, TG⟩ := isTransition_and_transitionPotential_eq_gaugeTransform h0 u0
    have := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition TR h.contDiff_potential.contDiffOn (fun x _ => by rw [TG]) y trivial
    show selfDualFieldStrength Frame.flat (gaugeTransform Frame.flat h0 v.potential) y = 0
    rw [this.2.1]
    simp [h.selfDualFieldStrength_eq_zero]

theorem energyDensity_eq_of_potential_eq_gaugeTransform (v' : TwoChartConnection r s) (h : v.IsSmoothAntiSelfDual) (h0 : RealFourSpace → GaugeAmbientAlgebra r s) (u0 : IsSmoothUnitaryOn h0 univ)
    (hA : v'.potential = gaugeTransform Frame.flat h0 v.potential) : v'.energyDensity = v.energyDensity := by
  funext y
  obtain ⟨TR, TG⟩ := isTransition_and_transitionPotential_eq_gaugeTransform h0 u0
  have := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := v'.potential) (A' := v.potential) TR h.contDiff_potential.contDiffOn (fun x _ => by rw [hA, TG]) y trivial
  simp only [TwoChartConnection.energyDensity, antiSelfDualEnergyDensity]
  rw [this.2.2.2.2.2.1]
  rfl

theorem groupAction_mem_chiralAdjointL2Kernel_of_gaugeTransform (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (v w : TwoChartConnection r s) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    (ug : IsSmoothUnitaryOn g univ) (hv : ContDiff ℝ ∞ v.potential) (hw : w.potential = gaugeTransform Frame.flat g v.potential)
    (ψ : RealFourSpace → V) (hψ : ψ ∈ v.chiralAdjointL2Kernel P) : (fun y => P.groupAction (g y) (ψ y)) ∈ w.chiralAdjointL2Kernel P := by
  obtain ⟨TR, TG⟩ := isTransition_and_transitionPotential_eq_gaugeTransform g ug
  obtain ⟨hs, hD, hi⟩ := hψ
  refine ⟨?_, ?_, ?_⟩
  · exact (hP.contDiff_groupAction.comp (contDiffOn_univ.1 ug.contDiffOn)).clm_apply hs
  · intro y
    have := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := w.potential) (A' := v.potential) (Φ := fun y => P.groupAction (g y) (ψ y)) hP TR hv.contDiffOn
      hs.contDiffOn (fun x _ => by rw [hw, TG])).2 (fun x _ => by simp [QuaternionicRepresentation.negativeAction, hP.quaternionMul_one]) y trivial
    rw [this]
    simp [hD]
  · refine hi.congr (Eventually.of_forall fun y => ?_)
    have := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP (TR.mem_unitary y trivial)).1 (ψ y)
    simp [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one] at this
    simp only
    rw [this]

theorem adjointAction_mem_codiffSelfDualL2Kernel_of_gaugeTransform (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (v w : TwoChartConnection r s) (g : RealFourSpace → GaugeAmbientAlgebra r s)
    (ug : IsSmoothUnitaryOn g univ) (hw : w.potential = gaugeTransform Frame.flat g v.potential)
    (α : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (hα : α ∈ v.codiffSelfDualL2Kernel) : (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (α y)) ∈ w.codiffSelfDualL2Kernel := by
  obtain ⟨TR, TG⟩ := isTransition_and_transitionPotential_eq_gaugeTransform g ug
  obtain ⟨hs, hD, hi⟩ := hα
  have par := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (A := w.potential) (A' := v.potential) hP TR (fun x _ => by rw [hw, TG])).2.2
  have hO : ∀ x, SpinGaugeMonoid.frameChange (fun x => ((1 : ℍ), (1 : ℍ), g x)) x = 1 := fun x => by
    simp [SpinGaugeMonoid.frameChange, (Fact.out : LeftRightMulIsDoubleCover).2.1]
  have hpull : (adjointConnection v.potential).pullback id (SpinGaugeMonoid.frameChange (fun x => ((1 : ℍ), (1 : ℍ), g x))) = adjointConnection v.potential := by
    funext x i
    simp [Connection.pullback, hO]
  rw [hpull] at par
  have par2 := ((Fact.out : ParallelMapProperties).isParallel_cotangentTensorMap isOpen_univ par).1
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiffOn_univ.1 par2.contDiffOn).clm_apply hs
  · intro y
    have hc : covariantDeriv Frame.flat ((adjointConnection w.potential).cotangentTensor Frame.flat) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (α y)) y =
        pullbackTensorMap 1 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g y))) (covariantDeriv Frame.flat ((adjointConnection v.potential).cotangentTensor Frame.flat) α y) := by
      refine PiLp.ext fun i => ?_
      rw [cotangentTensorMap_one_apply]
      exact (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq isOpen_univ par2 y trivial
        (hs.differentiable (by simp) y) i
    have TS := ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (p := 1) (q := 1) (InfinitesimalGaugeAlgebra.adjointAction (g y)) (by simp) (by simp)).1
    rw [star_one, (Fact.out : LeftRightMulIsDoubleCover).2.1] at TS
    have hD' := hD y
    unfold codiffSelfDualOperator at hD' ⊢
    rw [firstOrderOperator_eq_principalSymbol_covariantDeriv] at hD' ⊢
    rw [hc, ← ContinuousLinearMap.comp_apply, TS, ContinuousLinearMap.comp_apply, hD', map_zero]
  · refine hi.congr (Eventually.of_forall fun y => ?_)
    have := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP (TR.mem_unitary y trivial)).2.2.1
    simp only
    rw [norm_cotangentTensorMap_one _ this]

end EnergyDensity
end MonopoleEquations
