import MonopoleEquations.BubblingCompactness.LocalSmoothConvergenceGaugeTransform
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CurvatureGaugeCovariant]

theorem tendstoSmoothLocally_gaugeTransform_mul_of_tendsto_one {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {D : ι → LocalConfiguration r s V} {g0 u h : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {U0 : Set RealFourSpace} {e' : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hg : ConvergesAfterGauge P l D g0 ⟨U0, e', A, Φ⟩)
    {B : Set RealFourSpace} (hB : IsOpen B) (hBU : B ⊆ U0)
    (hok : ∀ᶠ n in (l : Filter ι), ((D n).restrict B).IsSmooth ∧ IsSmoothUnitaryOn (g0 n) B ∧ IsSmoothUnitaryOn (h n) B ∧
      EqOn (u n) (fun y => h n y * g0 n y) B)
    (hh : TendstoSmoothLocally (l : Filter ι) B h (fun _ => 1)) :
    (∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (u n) B) ∧
    TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).potential) A ∧
    TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).spinor) Φ := by
  refine ⟨hok.mono fun n hn => ⟨?_, fun y hy => ?_⟩, ?_, ?_⟩
  · exact (hn.2.2.1.contDiffOn.mul hn.2.1.contDiffOn).congr fun y hy => hn.2.2.2 hy
  · rw [hn.2.2.2 hy]; exact mul_mem (hn.2.2.1.mem_unitary y hy) (hn.2.1.mem_unitary y hy)
  · have he : TendstoSmoothLocally (l : Filter ι) B (fun n => (D n).frame) e' := tendstoSmoothLocally_mono hg.tendsto_frame hB hBU
    have hA0 : TendstoSmoothLocally (l : Filter ι) B (fun n => gaugeTransform (D n).frame (g0 n) (D n).potential) A :=
      tendstoSmoothLocally_mono hg.tendsto_potential hB hBU
    have := tendstoSmoothLocally_gaugeTransform he hh hA0
    rw [gaugeTransform_one] at this
    refine tendstoSmoothLocally_of_eventually_eqOn this (hok.mono fun n hn y hy => ?_)
    obtain ⟨hD, hg0, hh0, heq⟩ := hn
    have hcov := ((Fact.out : CurvatureGaugeCovariant) r s (D n).frame B (D n).potential (g0 n) hD.frame_isSmoothOn hD.potential_contDiffOn hg0).2.2.2.1
      (h n) hh0 hy
    show gaugeTransform (D n).frame (u n) (D n).potential y = _
    rw [gaugeTransform_eqOn_of_eqOn hB heq hy, hcov]
  · have hΦ0 : TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (g0 n)).spinor) Φ := tendstoSmoothLocally_mono hg.tendsto_spinor hB hBU
    have hact : TendstoSmoothLocally (l : Filter ι) B (fun n y => P.groupAction (h n y)) (fun _ => P.groupAction 1) :=
      hh.comp_contDiffOn isOpen_univ hP.contDiff_groupAction.contDiffOn (mapsTo_univ _ _)
    have h2 := hact.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hΦ0
    have h3 : TendstoSmoothLocally (l : Filter ι) B
        (fun n y => P.groupAction (h n y) (((D n).applyGaugeTransform P (g0 n)).spinor y)) Φ :=
      h2.congr_of_forall_eq (fun _ _ => rfl) (fun y => by simp [hP.groupAction_one])
    refine tendstoSmoothLocally_of_eventually_eqOn h3 (hok.mono fun n hn y hy => ?_)
    show P.groupAction (u n y) ((D n).spinor y) = _
    rw [hn.2.2.2 hy, hP.groupAction_mul]; rfl

end LocalSmoothConvergence
end MonopoleEquations
