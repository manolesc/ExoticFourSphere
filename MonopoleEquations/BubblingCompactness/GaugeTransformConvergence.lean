import MonopoleEquations.BubblingCompactness.LimitBundleChartOverlaps
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitConfigurationConvergence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type}
  {l : Ultrafilter ι} {M' : CompatibleMetric B} {Bn : ι → LiftedPrincipalBundle P 𝒜} {M : ∀ n, CompatibleMetric (Bn n)}
  {c : ι → Configuration 𝒜 r s V} {S : Set X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c' : Configuration 𝒜 r s V}

variable [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem eventuallyUnitaryLocally_transition_mul_star (hS : S.Finite) (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (a b : Fin 𝒜.numCharts) :
    EventuallyUnitaryLocally (l : Filter ι) (fun n x => g n b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x))
      (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) := by
  have hA := isAdmissible 𝒜
  intro x hx
  obtain ⟨ρb, hρb, hub⟩ := (h.convergesAfterGauge b).eventuallyUnitaryLocally _ (transition_mem_chartTargetOver_compl hx.1 hx.2)
  obtain ⟨ρ, hρ, hsub, hmaps⟩ := exists_ball_subset_overlap_mapsTo_ball hS hx hρb
  refine ⟨ρ, hρ, hub.mono fun n hu => ?_⟩
  have hVov : ball x ρ ⊆ 𝒜.overlap a b := fun y hy => (hsub hy).1
  have hψV : ContDiffOn ℝ ∞ (𝒜.transition a b) (ball x ρ) := (hA.contDiffOn_transition a b).mono hVov
  have hh : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b)) (ball x ρ) :=
    ⟨(contDiffOn_gaugePart ((Bn n).contDiffOn_liftedTransition a b)).mono hVov,
      fun y hy => (mem_unitary_spinGaugeMonoid_iff.1 ((Bn n).liftedTransition_mem_unitary a b y (hVov hy))).2.2⟩
  exact ⟨(hu.contDiffOn.comp hψV (fun y hy => (hmaps hy).1)).mul (contDiffOn_star hh.contDiffOn),
    fun y hy => mul_mem (hu.mem_unitary _ (hmaps hy).1) (Unitary.star_mem (hh.mem_unitary y hy))⟩

theorem tendstoSmoothLocally_gaugeTransform_potential [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] (hS : S.Finite)
    (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (a b : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) (fun n => (((M n).localConfiguration (c n) a).applyGaugeTransform P
      (fun x => g n b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x))).potential)
      (pullbackPotential (c'.potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) := by
  have hA := isAdmissible 𝒜
  have hU' := isOpen_overlap_inter_chartTargetOver_compl hS a b
  have hψ : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) :=
    (hA.contDiffOn_transition a b).mono inter_subset_left
  have hm : MapsTo (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) (𝒜.chartTargetOver Sᶜ b) := fun x hx => transition_mem_chartTargetOver_compl hx.1 hx.2
  have hL : ContDiffOn ℝ ∞ (fun x => pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x)
      (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) :=
    contDiffOn_cotangentTensorMap ((contDiffOn_frameChange (B.contDiffOn_liftedTransition a b)).mono inter_subset_left) contDiffOn_const
  have hconv : TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) (fun n y => pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) y)
      (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) ((((M n).localConfiguration (c n) b).applyGaugeTransform P (g n b)).potential (𝒜.transition a b y)))
      (pullbackPotential (c'.potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) := tendstoSmoothLocally_clm_apply_comp hU' hψ hm hL (h.convergesAfterGauge b).tendsto_potential
  refine tendstoSmoothLocally_of_locally_eventuallyEq hconv (fun x hx => ?_)
  obtain ⟨ρb, hρb, hub⟩ := (h.convergesAfterGauge b).eventuallyUnitaryLocally _ (hm hx)
  obtain ⟨ρ, hρ, hsub, hmaps⟩ := exists_ball_subset_overlap_mapsTo_ball hS hx hρb
  refine ⟨ρ, hρ, (h.convergentFrameFamily.eventually_sameSpin_isSmoothConfiguration.and hub).mono fun n hn => ?_⟩
  obtain ⟨⟨hsib, hc⟩, hu⟩ := hn
  have hVov : ball x ρ ⊆ 𝒜.overlap a b := fun y hy => (hsub hy).1
  have hVU : ball x ρ ⊆ 𝒜.chartTarget a := fun y hy => hA.overlap_subset a b (hVov hy)
  have hiso := ((M n).isTransition a b).isLocalIsometry
  have heV : ((M n).frame a).IsSmoothOn (ball x ρ) := isSmoothOn_mono ((M n).frame_isSmoothOn a) isOpen_ball hVU
  have hW : IsOpen (ball (𝒜.transition a b x) ρb ∩ 𝒜.chartTarget b) := isOpen_ball.inter (hA.isOpen_chartTarget b)
  have heW : ((M n).frame b).IsSmoothOn (ball (𝒜.transition a b x) ρb ∩ 𝒜.chartTarget b) :=
    isSmoothOn_mono ((M n).frame_isSmoothOn b) hW inter_subset_right
  have hψV : ContDiffOn ℝ ∞ (𝒜.transition a b) (ball x ρ) := (hA.contDiffOn_transition a b).mono hVov
  have hfd : ∀ y ∈ ball x ρ, fderiv ℝ (𝒜.transition a b) y ∘L (M n).frame a y =
      (M n).frame b (𝒜.transition a b y) ∘L SpinGaugeMonoid.frameChange (B.liftedTransition a b) y := fun y hy => by
    rw [← frameChange_eq_of_hasSameSpinAndCocycleDefect hsib (hVov hy)]; exact hiso.fderiv_comp_frame_eq y (hVov hy)
  have hAb : ContDiffOn ℝ ∞ ((c n).potential b) (ball (𝒜.transition a b x) ρb ∩ 𝒜.chartTarget b) :=
    (hc.isConnection.smooth b).mono inter_subset_right
  obtain ⟨hQs, -, -, hpg⟩ := (Fact.out : FieldStrengthPullbackNaturality) r s ((M n).frame a) ((M n).frame b) (ball x ρ)
    (ball (𝒜.transition a b x) ρb ∩ 𝒜.chartTarget b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) ((c n).potential b) heV heW hψV hmaps hfd hAb
  have hpg' := hpg (g n b) (hu.contDiffOn.mono inter_subset_left)
  have hh : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b)) (ball x ρ) :=
    ⟨(contDiffOn_gaugePart ((Bn n).contDiffOn_liftedTransition a b)).mono hVov,
      fun y hy => (mem_unitary_spinGaugeMonoid_iff.1 ((Bn n).liftedTransition_mem_unitary a b y (hVov hy))).2.2⟩
  have hg' : IsSmoothUnitaryOn (fun y => g n b (𝒜.transition a b y) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) y)) (ball x ρ) :=
    ⟨(hu.contDiffOn.comp hψV (fun y hy => (hmaps hy).1)).mul (contDiffOn_star hh.contDiffOn),
      fun y hy => mul_mem (hu.mem_unitary _ (hmaps hy).1) (Unitary.star_mem (hh.mem_unitary y hy))⟩
  obtain ⟨-, -, -, hlaw, -⟩ := (Fact.out : CurvatureGaugeCovariant) r s ((M n).frame a) (ball x ρ)
    (pullbackPotential ((c n).potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b)) heV hQs hh
  have h1 := hlaw _ hg'
  intro y hy
  have s1 : gaugeTransform ((M n).frame a) (fun y => g n b (𝒜.transition a b y) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) y)) ((c n).potential a) y
      = gaugeTransform ((M n).frame a) (fun y => g n b (𝒜.transition a b y) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) y))
        (gaugeTransform ((M n).frame a) (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b)) (pullbackPotential ((c n).potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)))) y :=
    gaugeTransform_congr isOpen_ball (fun _ _ => rfl) (fun z hz => potential_eq_gaugeTransform_pullbackPotential hsib hc (hVov hz)) hy
  have s3 : gaugeTransform ((M n).frame a) (fun z => g n b (𝒜.transition a b z) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) z) *
      SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) z) (pullbackPotential ((c n).potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) y =
      gaugeTransform ((M n).frame a) (fun z => g n b (𝒜.transition a b z)) (pullbackPotential ((c n).potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) y :=
    gaugeTransform_congr isOpen_ball
      (fun z hz => by simp only [mul_assoc, Unitary.star_mul_self_of_mem (hh.mem_unitary z hz), mul_one])
      (fun _ _ => rfl) hy
  have key : gaugeTransform ((M n).frame a) (fun y => g n b (𝒜.transition a b y) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) y)) ((c n).potential a) y
      = pullbackPotential (gaugeTransform ((M n).frame b) (g n b) ((c n).potential b)) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) y := by
    rw [s1, h1 hy, s3]; exact (hpg' hy).symm
  exact key

theorem tendstoSmoothLocally_gaugeTransform_spinor (hP : P.IsQuaternionicUnitary) (hS : S.Finite) (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c')
    (a b : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) (fun n => (((M n).localConfiguration (c n) a).applyGaugeTransform P
      (fun x => g n b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x))).spinor)
      (fun x => P.quaternionMul (B.liftedTransition a b x).1 (c'.matterField b (𝒜.transition a b x))) := by
  have hA := isAdmissible 𝒜
  have hU' := isOpen_overlap_inter_chartTargetOver_compl hS a b
  have hψ : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) :=
    (hA.contDiffOn_transition a b).mono inter_subset_left
  have hm : MapsTo (𝒜.transition a b) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) (𝒜.chartTargetOver Sᶜ b) := fun x hx => transition_mem_chartTargetOver_compl hx.1 hx.2
  have hL : ContDiffOn ℝ ∞ (fun x => P.quaternionMul (B.liftedTransition a b x).1) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) :=
    P.quaternionMul.contDiff.comp_contDiffOn ((B.contDiffOn_liftedTransition a b).fst.mono inter_subset_left)
  have hconv := tendstoSmoothLocally_clm_apply_comp hU' hψ hm hL (h.convergesAfterGauge b).tendsto_spinor
  refine tendstoSmoothLocally_of_locally_eventuallyEq hconv (fun x hx => ?_)
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU' x hx
  refine ⟨ρ, hρ, h.convergentFrameFamily.eventually_sameSpin_isSmoothConfiguration.mono fun n hn y hy => ?_⟩
  exact groupAction_matterField_eq_quaternionMul hP hn.1 hn.2 (hb hy).1 _

end LimitConfigurationConvergence
end MonopoleEquations
