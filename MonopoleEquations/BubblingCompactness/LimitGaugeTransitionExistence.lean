import MonopoleEquations.BubblingCompactness.GaugeTransformConvergence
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

theorem convergesAfterGauge_pullback [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] (hP : P.IsQuaternionicUnitary) (hS : S.Finite)
    (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (a b : Fin 𝒜.numCharts) :
    ConvergesAfterGauge P (l : Filter ι) (fun n => (M n).localConfiguration (c n) a)
      (fun n x => g n b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x))
      ⟨𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a, M'.frame a, pullbackPotential (c'.potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)),
        fun x => P.quaternionMul (B.liftedTransition a b x).1 (c'.matterField b (𝒜.transition a b x))⟩ where
  frame_isSmoothOn := isSmoothOn_mono (h.convergesAfterGauge a).frame_isSmoothOn (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right
  eventuallySmoothLocally := fun x hx => (h.convergesAfterGauge a).eventuallySmoothLocally x hx.2
  eventuallyUnitaryLocally := eventuallyUnitaryLocally_transition_mul_star hS h a b
  tendsto_frame := tendstoSmoothLocally_mono (h.convergesAfterGauge a).tendsto_frame (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right
  tendsto_potential := tendstoSmoothLocally_gaugeTransform_potential hS h a b
  tendsto_spinor := tendstoSmoothLocally_gaugeTransform_spinor hP hS h a b

theorem convergesAfterGauge_restrict_overlap (hS : S.Finite) (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (a b : Fin 𝒜.numCharts) :
    ConvergesAfterGauge P (l : Filter ι) (fun n => (M n).localConfiguration (c n) a) (fun n => g n a)
      ⟨𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a, M'.frame a, c'.potential a, c'.matterField a⟩ where
  frame_isSmoothOn := isSmoothOn_mono (h.convergesAfterGauge a).frame_isSmoothOn (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right
  eventuallySmoothLocally := fun x hx => (h.convergesAfterGauge a).eventuallySmoothLocally x hx.2
  eventuallyUnitaryLocally := fun x hx => (h.convergesAfterGauge a).eventuallyUnitaryLocally x hx.2
  tendsto_frame := tendstoSmoothLocally_mono (h.convergesAfterGauge a).tendsto_frame (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right
  tendsto_potential := tendstoSmoothLocally_mono (h.convergesAfterGauge a).tendsto_potential (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right
  tendsto_spinor := tendstoSmoothLocally_mono (h.convergesAfterGauge a).tendsto_spinor (isOpen_overlap_inter_chartTargetOver_compl hS a b) inter_subset_right

theorem exists_limit_gaugeTransition [Fact GaugeLimitsDifferByTransform] [Fact FieldStrengthPullbackNaturality] [Fact SmoothExtensionAcrossShadowRays] [Fact CurvatureGaugeCovariant] (hP : P.IsQuaternionicUnitary)
    (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (a b : Fin 𝒜.numCharts) :
    ∃ t : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn t (𝒜.overlap a b) ∧
      TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a)
        (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x * star (g n b (𝒜.transition a b x))) t ∧
      EqOn (c'.potential a) (gaugeTransform (M'.frame a) t (pullbackPotential (c'.potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)))) (𝒜.overlap a b) ∧
      ∀ x ∈ 𝒜.overlap a b, c'.matterField a x = P.quaternionMul (B.liftedTransition a b x).1 (P.groupAction (t x) (c'.matterField b (𝒜.transition a b x))) := by
  have hS := h.finite_singularSet
  have hA := isAdmissible 𝒜
  obtain ⟨t, ht, hts, htA, htΦ⟩ := (Fact.out : GaugeLimitsDifferByTransform) r s V P (fun _ => 0) hP ι l _ _ _ _ _
    _ _ _ _ (convergesAfterGauge_restrict_overlap hS h a b) (convergesAfterGauge_pullback hP hS h a b)
  have hov := hA.isOpen_overlap a b
  have hfin := chartTargetOver_finite (𝒜 := 𝒜) hS a
  have hd := overlap_diff_chartTargetOver (𝒜 := 𝒜) (S := S) a b
  have hM'ov : (M'.frame a).IsSmoothOn (𝒜.overlap a b) := isSmoothOn_mono (M'.frame_isSmoothOn a) hov (hA.overlap_subset a b)
  obtain ⟨hQ, -⟩ := (Fact.out : FieldStrengthPullbackNaturality) r s (M'.frame a) (M'.frame b) (𝒜.overlap a b) (𝒜.chartTarget b) (𝒜.transition a b)
    (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) (c'.potential b) hM'ov (M'.frame_isSmoothOn b) (hA.contDiffOn_transition a b) (M'.isTransition a b).isLocalIsometry.mapsTo
    (M'.isTransition a b).isLocalIsometry.fderiv_comp_frame_eq (h.isSmooth_potential b)
  obtain ⟨t', ht', ht't, ht'A⟩ := ((Fact.out : SmoothExtensionAcrossShadowRays) (𝒜.overlap a b) (𝒜.chartTargetOver S a) (𝒜.chartTargetOver S a) hov
    hfin (Or.inl rfl)).2 r s (M'.frame a) _ (c'.potential a) t hM'ov hQ ((h.isSmooth_potential a).mono (hA.overlap_subset a b))
    (by rw [hd]; exact ht) (by rw [hd]; exact htA)
  refine ⟨t', ht', ?_, ht'A, ?_⟩
  · have e1 := tendstoSmoothLocally_congr_limit hts (fun x hx => ht't (by rw [hd]; exact hx))
    exact e1.congr_of_forall_eq (fun n x => by simp only [star_mul, star_star, mul_assoc]) (fun _ => rfl)
  · have hc1 : ContinuousOn (c'.matterField a) (𝒜.overlap a b) :=
      (h.isSmooth_matterField a).continuousOn.mono (hA.overlap_subset a b)
    have hc2 : ContinuousOn (fun x => P.quaternionMul (B.liftedTransition a b x).1 (P.groupAction (t' x) (c'.matterField b (𝒜.transition a b x))))
        (𝒜.overlap a b) :=
      ContinuousOn.clm_apply (P.quaternionMul.continuous.comp_continuousOn (B.contDiffOn_liftedTransition a b).fst.continuousOn)
        (ContinuousOn.clm_apply (hP.contDiff_groupAction.continuous.comp_continuousOn ht'.contDiffOn.continuousOn)
          ((h.isSmooth_matterField b).continuousOn.comp (hA.contDiffOn_transition a b).continuousOn
            (fun y hy => hA.overlap_subset b a (hA.transition_mem_overlap a b y hy))))
    refine eqOn_of_eqOn_diff_finite hov hfin hc1 hc2 (fun y hy => ?_)
    have hy' : y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a := by rw [← hd]; exact hy
    rw [htΦ hy', ht't hy]
    have hq := congrArg (fun L => L (c'.matterField b (𝒜.transition a b y))) (hP.groupAction_commute_quaternionMul (t y) (B.liftedTransition a b y).1)
    simpa only [ContinuousLinearMap.mul_apply] using hq

end LimitConfigurationConvergence
end MonopoleEquations
