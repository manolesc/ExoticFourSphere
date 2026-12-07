import MonopoleEquations.RadialAndCylinderGauges.CylinderFrameFixedGauge
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace CylinderFramePeriodicity
open PlanarFieldEquations

theorem conformalCoordChange_exp [Fact CylinderChartProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ConformalCoordChange Set.univ (cylinderMetric τ) puncturedPlane (warpedMetric τ) Complex.exp (fun w => w.im) :=
  ((Fact.out : CylinderChartProperties).1 τ hτ).1

theorem contDiff_toCylinderFrame [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiff ℝ ∞ (toCylinderFrame c) :=
  contDiffOn_univ.1 ((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ (conformalCoordChange_exp ⟨le_refl 0, zero_le_one⟩) 1 (one_mem _) c hc).1

theorem toCylinderFrame_gaugeAction [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (g : ℂ → GaugeAmbientAlgebra 2 2)
    (c : ℂ → FieldSpace) (hg : IsSmoothUnitaryGauge puncturedPlane g) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    toCylinderFrame (planarGaugeAction (warpedMetric τ) g c) = planarGaugeAction (cylinderMetric τ) (fun w => g (Complex.exp w)) (toCylinderFrame c) := by
  funext w
  have := (((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ (conformalCoordChange_exp hτ) 1 (one_mem _) c hc).2 w (Set.mem_univ _)).2.2.2.1 g hg
  simp only [one_mul, star_one, mul_one] at this
  exact this.symm

theorem conformalCoordChange_add_piMulI [Fact CylinderChartProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ConformalCoordChange Set.univ (cylinderMetric τ) Set.univ (cylinderMetric τ) (fun w => w + piMulI) (fun _ => 0) where
  isSmoothPositiveOn_source := (conformalCoordChange_exp hτ).isSmoothPositiveOn_source
  isSmoothPositiveOn_target := (conformalCoordChange_exp hτ).isSmoothPositiveOn_source
  differentiableOn := (differentiable_id.add_const _).differentiableOn
  mapsTo := Set.mapsTo_univ _ _
  contDiffOn_arg := contDiffOn_const
  deriv_eq z _ := by simp [(cylinderMetric_add_piMulI τ z).1]
  firstFiberWarp_eq z _ := (cylinderMetric_add_piMulI τ z).2.1.symm
  secondFiberWarp_eq z _ := (cylinderMetric_add_piMulI τ z).2.2.symm

theorem isGaugePeriodic_fieldSymmetryAction_of_satisfiesShiftRelation [Fact ActionKernelProperties] (h γ : GaugeAmbientAlgebra 2 2) (k : ℂ → GaugeAmbientAlgebra 2 2) (f : ℂ → FieldSpace) (hγ : γ ∈ actionKernel)
    (hk : SatisfiesShiftRelation Set.univ h γ k) (hf : IsGaugePeriodic h f) : IsGaugePeriodic (star imaginaryUnitGauge) fun w => fieldSymmetryAction (1, 1, k w) (f w) := by
  intro w
  simp only
  rw [hf w]
  simp only [← rotationLift_zero]
  rw [fieldSymmetryAction_rotationLift_rotationLift, fieldSymmetryAction_rotationLift_rotationLift, hk w (Set.mem_univ _)]
  exact (fieldSymmetryAction_rotationLift_eq_of_mul_mem hγ (mul_assoc _ _ _).symm _ _).symm

theorem isGaugePeriodic_gaugeAction_of_satisfiesShiftRelation [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas] [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (h γ : GaugeAmbientAlgebra 2 2) (k : ℂ → GaugeAmbientAlgebra 2 2) (f : ℂ → FieldSpace)
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγ : γ ∈ actionKernel) (hkG : IsSmoothUnitaryGauge Set.univ k) (hk : SatisfiesShiftRelation Set.univ h γ k)
    (hs : ContDiff ℝ ∞ f) (hf : IsGaugePeriodic h f) : IsGaugePeriodic (star imaginaryUnitGauge) (planarGaugeAction (cylinderMetric τ) k f) := by
  have hpull : fieldPullback (fun w => w + piMulI) (fun _ => rotationLift 0 h) f = f := by
    funext w; rw [hf w, ← rotationLift_zero]; rfl
  set g : ℂ → GaugeAmbientAlgebra 2 2 := fun w => star h * k (w - piMulI) * h with hgdef
  have hgG : IsSmoothUnitaryGauge Set.univ g :=
    ⟨((contDiff_const.mul ((contDiffOn_univ.1 hkG.contDiffOn).comp (contDiff_id.sub contDiff_const))).mul
      contDiff_const).contDiffOn,
      fun z _ => mul_mem (mul_mem (Unitary.star_mem hh) (hkG.mem_unitary _ (Set.mem_univ _))) hh⟩
  have hgk : (fun y => h * g (y + piMulI) * star h) = k := by
    funext y
    simp only [hgdef, add_sub_cancel_right]
    rw [← mul_assoc, ← mul_assoc, hh.2, one_mul, mul_assoc, hh.2, mul_one]
  have hsm : (cylinderMetric τ).IsSmoothPositiveOn Set.univ := (conformalCoordChange_exp hτ).isSmoothPositiveOn_source
  have hc0 : IsSmoothUnitaryGauge Set.univ (fun _ : ℂ => star h * star imaginaryUnitGauge) :=
    ⟨contDiffOn_const, fun _ _ => mul_mem (Unitary.star_mem hh) (Unitary.star_mem SymmetryGroupAction.imaginaryUnitGauge_mem_unitary)⟩
  have hgf : ∀ x, planarGaugeAction (cylinderMetric τ) g f x = fieldSymmetryAction (rotationLift 0 (star h * star imaginaryUnitGauge)) (planarGaugeAction (cylinderMetric τ) k f x) := by
    intro x
    have e1 : g = fun x => γ * (((fun _ : ℂ => star h * star imaginaryUnitGauge) * k) x) := by
      funext x
      simp only [hgdef, Pi.mul_apply]
      rw [mul_assoc (star h), hk (x - piMulI) (Set.mem_univ _), sub_add_cancel]
      simp only [mul_assoc]
      rw [← mul_assoc (star h) γ, ← mul_comm_of_mem_actionKernel hγ (star h), mul_assoc]
    rw [e1, gaugeAction_mul_left_of_mem_actionKernel hγ, ((Fact.out : GaugeActionCoordFormulas) (cylinderMetric τ) Set.univ hsm _ hc0 f hs.contDiffOn).2.1 k hkG x
      (Set.mem_univ _), gaugeAction_const]
  have key : ∀ z, planarGaugeAction (cylinderMetric τ) k f z = fieldSymmetryAction (rotationLift 0 h) (planarGaugeAction (cylinderMetric τ) g f (z + piMulI)) := by
    intro z
    have := (((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ (conformalCoordChange_add_piMulI hτ) h hh f hs.contDiffOn).2 z (Set.mem_univ _)).2.2.2.1 g hgG
    calc planarGaugeAction (cylinderMetric τ) k f z = planarGaugeAction (cylinderMetric τ) (fun y => h * g (y + piMulI) * star h)
          (fieldPullback (fun w => w + piMulI) (fun _ => rotationLift 0 h) f) z := by rw [hgk, hpull]
      _ = fieldPullback (fun w => w + piMulI) (fun _ => rotationLift 0 h) (planarGaugeAction (cylinderMetric τ) g f) z := this
      _ = fieldSymmetryAction (rotationLift 0 h) (planarGaugeAction (cylinderMetric τ) g f (z + piMulI)) := rfl
  intro z
  rw [key z, hgf (z + piMulI), fieldSymmetryAction_rotationLift_rotationLift, ← rotationLift_zero, ← mul_assoc, hh.2, one_mul, add_zero]

end CylinderFramePeriodicity
open PlanarFieldEquations CylinderFramePeriodicity

theorem cylinderCoverProperties_holds [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas] [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] : CylinderCoverProperties :=
  ⟨fun τ _ w => cylinderMetric_add_piMulI τ w,
    fun c => ⟨fun _ hz => ofCylinderFrame_toCylinderFrame c hz, spinorPlaneFrame_toCylinderFrame c, norm_fiberPotential_toCylinderFrame c, fun τ w => potential_toCylinderFrame τ c w, contDiff_toCylinderFrame c,
      isGaugePeriodic_toCylinderFrame c⟩,
    fun f hs hf => ofCylinderFrame_of_isGaugePeriodic f hs hf, fun G hG hn => isSmoothUnitaryGauge_comp_log_of_periodic G hG hn,
    fun _ hτ g c hg hc => toCylinderFrame_gaugeAction hτ g c hg hc,
    fun _ hτ h γ k f hh hγ hkG hk hs hf =>
      ⟨isGaugePeriodic_gaugeAction_of_satisfiesShiftRelation hτ h γ k f hh hγ hkG hk hs hf, isGaugePeriodic_fieldSymmetryAction_of_satisfiesShiftRelation h γ k f hγ hk hf⟩⟩

instance instFactGaugeCovarianceZeroSet [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas]
    [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] : Fact CylinderCoverProperties := ⟨cylinderCoverProperties_holds⟩

end MonopoleEquations
