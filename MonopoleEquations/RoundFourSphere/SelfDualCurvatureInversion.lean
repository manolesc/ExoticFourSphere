import MonopoleEquations.RoundFourSphere.ChiralOperatorInversionCovariance
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionCovariance
variable {r s : ℕ}

theorem potential_add_smul_eq_gaugeTransform {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {a a1 : GaugePotential r s} (h : v.IsAdjointOneForm a a1) (σ : ℝ) (x : RealFourSpace)
    (hx : x ≠ 0) : (v.potential + σ • a) x =
      gaugeTransform Frame.flat v.clutchingMap (pullbackPotential (v.potentialAtInfinity + σ • a1) quaternionNegInv (fderiv ℝ quaternionNegInv)) x := by
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero x hx, h.eq_norm_inv_pow_smul x hx]
  ext i : 1
  simp only [gaugeTransform, pullbackPotential, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, map_add,
    map_smul, cotangentTensorMap_apply, map_sum, pow_zero, one_smul, ContinuousLinearMap.id_apply]
  abel

theorem sq_smul_selfDualFieldStrength_eq_of_eq_gaugeTransform [Fact ConstantCurvatureModels] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : IsClutchingMap g) {B0 B1 : GaugePotential r s} (h0 : ContDiff ℝ ∞ B0) (h1 : ContDiff ℝ ∞ B1)
    (hc : ∀ x, x ≠ 0 → B0 x = gaugeTransform Frame.flat g (pullbackPotential B1 quaternionNegInv (fderiv ℝ quaternionNegInv)) x) {y : RealFourSpace}
    (hy : y ≠ 0) : roundConformalFactor y ^ 2 • selfDualFieldStrength Frame.flat B0 y =
      selfDualTensorMap (clutchingTransition g y).1 (InfinitesimalGaugeAlgebra.adjointAction (g y)) (roundConformalFactor (quaternionNegInv y) ^ 2 • selfDualFieldStrength Frame.flat B1 (quaternionNegInv y)) := by
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  have hT := isTransition_stereographicSphere_quaternionNegInv hg
  have hE := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := fun w => roundConformalFactor w • B0 w) hT
    (contDiff_roundConformalFactor.smul h1).contDiffOn (fun x hx => smul_eq_transitionPotential_of_eq_gaugeTransform hx (hc x hx)) y hy).2.1
  have hC : ∀ (B : GaugePotential r s), ContDiff ℝ ∞ B → ∀ x,
      selfDualFieldStrength Frame.stereographicSphere (fun w => roundConformalFactor w • B w) x = roundConformalFactor x ^ 2 • selfDualFieldStrength Frame.flat B x := by
    intro B hB x
    have := (Fact.out : GaugeConformalChange).fieldStrength_conformalRescale (A := B) hf contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) x
      (mem_univ x) (hB.differentiable (by simp) x)
    rw [← stereographicSphere_eq_conformalRescale_flat] at this
    simp only [selfDualFieldStrength]
    rw [this, map_smul]
  have h2 : selfDualFieldStrength Frame.stereographicSphere (roundConformalFactor • B1) (quaternionNegInv y) = roundConformalFactor (quaternionNegInv y) ^ 2 • selfDualFieldStrength Frame.flat B1 (quaternionNegInv y) :=
    hC _ h1 (quaternionNegInv y)
  rw [hC _ h0, h2] at hE
  exact hE

theorem fieldStrength_add_smul [Fact FieldStrengthIdentities] {A a : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (σ : ℝ) (x : RealFourSpace) : fieldStrength Frame.flat (A + σ • a) x = fieldStrength Frame.flat A x +
      σ • antisymmetrize _ (covariantDeriv Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) a x) + (σ ^ 2) •
      (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) := by
  have hs : ContDiff ℝ ∞ (σ • a) := ha.const_smul σ
  have hc : covariantDeriv Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) (σ • a) x =
      σ • covariantDeriv Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) a x := by
    ext k : 1
    exact covariantDerivAlong_const_smul σ k
  ext i : 1
  ext j : 1
  rw [(Fact.out : FieldStrengthIdentities).fieldStrength_add (hA.differentiable (by simp) x) (hs.differentiable (by simp) x) i j, hc]
  simp only [map_smul, PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, ContinuousLinearMap.coe_smul',
    smul_smul, sq]

theorem selfDualFieldStrength_add_smul_sub_eq_two_smul [Fact FieldStrengthIdentities] [Fact CodiffSelfDualIdentities] {A a : GaugePotential r s} (hA : ContDiff ℝ ∞ A)
    (ha : ContDiff ℝ ∞ a) (x : RealFourSpace) : selfDualFieldStrength Frame.flat (A + (1 : ℝ) • a) x -
      selfDualFieldStrength Frame.flat (A + (-1 : ℝ) • a) x = (2 : ℝ) • (codiffSelfDualOperator Frame.flat (adjointConnection A) a x).snd := by
  rw [((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize Frame.flat (adjointConnection A) a x).2.1]
  simp only [selfDualFieldStrength, fieldStrength_add_smul hA ha, map_add, map_smul]
  module

theorem codiffSelfDualOperator_snd_potentialAtInfinity_eq_zero [Fact ConstantCurvatureModels] [Fact GaugeConformalChange] [Fact FieldEquationTransitionCovariance] [Fact FieldStrengthIdentities] [Fact CodiffSelfDualIdentities]
    [Fact GaugeConnectionIdentities] [Fact CurvatureGaugeCovariant] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (a a1 : GaugePotential r s) (h : v.IsAdjointOneForm a a1)
    (hd : ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a y).snd = 0) :
    ∀ w, (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) a1 w).snd = 0 := by
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  have hz : ∀ w, w ≠ 0 → (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) a1 w).snd = 0 := by
    intro w hw
    have hy : quaternionNegInv w ≠ 0 := quaternionNegInv_ne_zero hw
    have hyw : quaternionNegInv (quaternionNegInv w) = w := quaternionNegInv_quaternionNegInv w
    have hT1 := sq_smul_selfDualFieldStrength_eq_of_eq_gaugeTransform (B0 := v.potential + (1 : ℝ) • a) (B1 := v.potentialAtInfinity + (1 : ℝ) • a1) hv.isClutchingMap (hv.contDiff_potential.add (h.contDiff.const_smul (1 : ℝ)))
      (hv.contDiff_potentialAtInfinity.add (h.contDiff_atInfinity.const_smul (1 : ℝ))) (potential_add_smul_eq_gaugeTransform hv h 1) hy
    have hT2 := sq_smul_selfDualFieldStrength_eq_of_eq_gaugeTransform (B0 := v.potential + (-1 : ℝ) • a) (B1 := v.potentialAtInfinity + (-1 : ℝ) • a1) hv.isClutchingMap (hv.contDiff_potential.add (h.contDiff.const_smul (-1 : ℝ)))
      (hv.contDiff_potentialAtInfinity.add (h.contDiff_atInfinity.const_smul (-1 : ℝ))) (potential_add_smul_eq_gaugeTransform hv h (-1)) hy
    rw [hyw] at hT1 hT2
    have hd0 := selfDualFieldStrength_add_smul_sub_eq_two_smul hv.contDiff_potential h.contDiff (quaternionNegInv w)
    rw [hd (quaternionNegInv w), smul_zero, sub_eq_zero] at hd0
    rw [hd0] at hT1
    have hE : selfDualTensorMap (clutchingTransition v.clutchingMap (quaternionNegInv w)).1 (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap (quaternionNegInv w))) (roundConformalFactor w ^ 2 •
        (selfDualFieldStrength Frame.flat (v.potentialAtInfinity + (1 : ℝ) • a1) w - selfDualFieldStrength Frame.flat (v.potentialAtInfinity + (-1 : ℝ) • a1) w)) = 0 := by
      rw [smul_sub, map_sub, ← hT1, ← hT2, sub_self]
    have hp : ‖(clutchingTransition v.clutchingMap (quaternionNegInv w)).1‖ = 1 := by
      simp [clutchingTransition, norm_smul, norm_toQuaternion, hy]
    have hiso := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ 0 v.clutchingMap (flat_isSmoothOn isOpen_compl_singleton)
      contDiffOn_const ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩).2.2.2.2.2.1 (quaternionNegInv w) hy
    have hn := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (clutchingTransition v.clutchingMap (quaternionNegInv w)).1 1 (InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap (quaternionNegInv w)))
      (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)).2.2.2 hp hiso
    have h1 := hn (roundConformalFactor w ^ 2 •
        (selfDualFieldStrength Frame.flat (v.potentialAtInfinity + (1 : ℝ) • a1) w - selfDualFieldStrength Frame.flat (v.potentialAtInfinity + (-1 : ℝ) • a1) w))
    rw [hE, norm_zero, eq_comm, norm_eq_zero, smul_eq_zero, selfDualFieldStrength_add_smul_sub_eq_two_smul hv.contDiff_potentialAtInfinity h.contDiff_atInfinity w, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (pow_ne_zero 2 (roundConformalFactor_pos w).ne')
    · rcases h1 with h1 | h1
      · norm_num at h1
      · exact h1
  have hcont : Continuous fun w => (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) a1 w).snd := by
    have hs := contDiffOn_firstOrderOperator_of_frame hf (contDiffOn_cotangentTensor hf ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature hf
      (contDiffOn_univ.2 hv.contDiff_potentialAtInfinity)).1.contDiffOn) (contDiffOn_univ.2 h.contDiff_atInfinity) (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s))
    exact (orthogonalSumSnd _ _).continuous.comp (contDiffOn_univ.1 hs).continuous
  intro w
  exact congr_fun (eq_zero_of_continuous_of_forall_ne_zero hcont hz) w

end InversionCovariance
end MonopoleEquations
