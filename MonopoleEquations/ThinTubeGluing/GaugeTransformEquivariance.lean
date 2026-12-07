import MonopoleEquations.ThinTubeGluing.SmoothUnitaryGaugeTransforms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeTransformEquivariance

theorem gaugeTransform_equivariant [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace →L[ℝ] RealFourSpace} {A : GaugePotential 2 2} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {h h' γ : GaugeAmbientAlgebra 2 2}
    (hI : e.IsLocalIsometry U e U ψ (fun _ => O)) (hA : ContDiffOn ℝ ∞ A U)
    (hAx : ∀ x ∈ U, A x = pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction h) (A (ψ x)))
    (hg : IsSmoothUnitaryOn g U) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hγ : γ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγ1 : InfinitesimalGaugeAlgebra.adjointAction γ = 1)
    (hgx : ∀ x ∈ U, g x * h = γ * (h' * g (ψ x))) :
    ∀ x ∈ U, gaugeTransform e g A x = pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction h') (gaugeTransform e g A (ψ x)) := by
  intro x hx
  have GC := (Fact.out : CurvatureGaugeCovariant)
  have PC := (Fact.out : FieldStrengthPullbackNaturality)
  have hU := hI.source_smoothOn.isOpen
  have hPC := PC 2 2 e e U U ψ (fun _ => O) A hI.source_smoothOn hI.source_smoothOn hI.contDiffOn hI.mapsTo hI.fderiv_comp_frame_eq hA
  have hB : ContDiffOn ℝ ∞ (pullbackPotential A ψ (fun _ => O)) U := hPC.1
  have hgψ : IsSmoothUnitaryOn (g ∘ ψ) U := isSmoothUnitaryOn_comp hg hI.contDiffOn hI.mapsTo
  have s1 : A x = gaugeTransform e (fun _ => h) (pullbackPotential A ψ (fun _ => O)) x := by
    ext i
    rw [gaugeTransform_const, hAx x hx]
    simp only [pullbackPotential]
    rw [adjointAction_cotangentTensorMap, ContinuousLinearMap.comp_id]
  have s2 : gaugeTransform e g A x = gaugeTransform e (fun y => g y * h) (pullbackPotential A ψ (fun _ => O)) x := by
    rw [gaugeTransform_apply_congr e g s1]
    exact (GC 2 2 e U _ (fun _ => h) hI.source_smoothOn hB (isSmoothUnitaryOn_const hh)).2.2.2.1 g hg hx
  have s3 : gaugeTransform e (fun y => g y * h) (pullbackPotential A ψ (fun _ => O)) x =
      gaugeTransform e (fun y => γ * (h' * g (ψ y))) (pullbackPotential A ψ (fun _ => O)) x :=
    gaugeTransform_apply_congr_of_eqOn e hU (fun y hy => hgx y hy) _ hx
  have hu : IsSmoothUnitaryOn (fun y => h' * g (ψ y)) U := isSmoothUnitaryOn_mul (isSmoothUnitaryOn_const hh') hgψ
  have s4 : gaugeTransform e (fun y => γ * (h' * g (ψ y))) (pullbackPotential A ψ (fun _ => O)) x =
      gaugeTransform e (fun _ => γ) (gaugeTransform e (fun y => h' * g (ψ y)) (pullbackPotential A ψ (fun _ => O))) x :=
    ((GC 2 2 e U _ _ hI.source_smoothOn hB hu).2.2.2.1 (fun _ => γ) (isSmoothUnitaryOn_const hγ) hx).symm
  have s5 : gaugeTransform e (fun _ => γ) (gaugeTransform e (fun y => h' * g (ψ y)) (pullbackPotential A ψ (fun _ => O))) x =
      gaugeTransform e (fun y => h' * g (ψ y)) (pullbackPotential A ψ (fun _ => O)) x := by
    ext i
    rw [gaugeTransform_const, hγ1]
    rfl
  have hgauge : gaugeTransform e (fun y => h' * g (ψ y)) (pullbackPotential A ψ (fun _ => O)) x =
      gaugeTransform e (fun _ => h') (gaugeTransform e (g ∘ ψ) (pullbackPotential A ψ (fun _ => O))) x :=
    ((GC 2 2 e U _ _ hI.source_smoothOn hB hgψ).2.2.2.1 (fun _ => h') (isSmoothUnitaryOn_const hh') hx).symm
  have s7 : gaugeTransform e (g ∘ ψ) (pullbackPotential A ψ (fun _ => O)) x = pullbackPotential (gaugeTransform e g A) ψ (fun _ => O) x :=
    (hPC.2.2.2 g hg.contDiffOn hx).symm
  rw [s2, s3, s4, s5, hgauge]
  ext i
  rw [gaugeTransform_const, s7]
  simp only [pullbackPotential]
  rw [adjointAction_cotangentTensorMap, ContinuousLinearMap.comp_id]

end GaugeTransformEquivariance
end MonopoleEquations
