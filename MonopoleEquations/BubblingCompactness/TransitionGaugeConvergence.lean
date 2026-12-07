import MonopoleEquations.BubblingCompactness.TransitionRefinement
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitBundleConstruction

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type} {l : Ultrafilter ι}

theorem starModule_quaternion : StarModule ℝ ℍ := ⟨fun c x => by ext <;> simp⟩
attribute [local instance] starModule_quaternion

theorem frame_isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' := ⟨hU', h.contDiffOn.mono hs, fun y hy => h.isInvertible y (hs hy)⟩

theorem gaugeTransform_congr_potential_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {y : RealFourSpace} (h : A y = A' y) :
    gaugeTransform e g A y = gaugeTransform e g A' y := by
  simp only [gaugeTransform, h]

theorem gaugeTransform_congr_gauge_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {y : RealFourSpace}
    (h : g =ᶠ[𝓝 y] g') : gaugeTransform e g A y = gaugeTransform e g' A y := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem contDiffOn_gaugePart_liftedTransition (α β : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun y => SpinGaugeMonoid.gaugePart (B.liftedTransition α β) y) (𝒜.overlap α β) :=
  contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn (B.contDiffOn_liftedTransition α β))

theorem gaugePart_liftedTransition_mem_unitary (α β : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.overlap α β) :
    SpinGaugeMonoid.gaugePart (B.liftedTransition α β) y ∈ unitary (GaugeAmbientAlgebra r s) := (mem_unitary_spinGaugeMonoid_iff.1 (B.liftedTransition_mem_unitary α β y hy)).2.2

theorem isSmoothUnitaryOn_comp_transition_mul_star {α β : Fin 𝒜.numCharts} {gb : RealFourSpace → GaugeAmbientAlgebra r s} {ψ : RealFourSpace → RealFourSpace} {Va Vb : Set RealFourSpace}
    (hgb : IsSmoothUnitaryOn gb Vb) (hψ : ContDiffOn ℝ ∞ ψ Va) (hm : MapsTo ψ Va Vb) (hs : Va ⊆ 𝒜.overlap α β) :
    IsSmoothUnitaryOn (fun y => gb (ψ y) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition α β) y)) Va :=
  ⟨(hgb.contDiffOn.comp hψ hm).mul ((starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn
      ((contDiffOn_gaugePart_liftedTransition (B := B) α β).mono hs)),
    fun y hy => mul_mem (hgb.mem_unitary _ (hm hy)) (Unitary.star_mem (gaugePart_liftedTransition_mem_unitary α β (hs hy)))⟩

theorem exists_ball_subset_mapsTo_ball {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hU : IsOpen U) (hx : x ∈ U)
    (hψ : ContinuousAt ψ x) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ ρ > 0, ball x ρ ⊆ U ∧ MapsTo ψ (ball x ρ) (ball (ψ x) ρ') := by
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hψ ρ' hρ'
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨min δ ε, lt_min hδ hε, (ball_subset_ball (min_le_right _ _)).trans hεU,
    fun y hy => mem_ball.2 (hδψ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)))⟩

theorem convergesAfterGauge_pullback_transition [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]
    (hP : P.IsQuaternionicUnitary) {M : ι → CompatibleMetric B} {M' : CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {α β : Fin 𝒜.numCharts}
    {U U' : Set RealFourSpace} {gb : ι → RealFourSpace → GaugeAmbientAlgebra r s} {Ab : GaugePotential r s} {Φb : RealFourSpace → V}
    (hU : IsOpen U) (hUo : U ⊆ 𝒜.overlap α β) (hU'β : U' ⊆ 𝒜.chartTarget β) (hm : MapsTo (𝒜.transition α β) U U')
    (hB : ConvergesAfterGauge P (l : Filter ι) (fun n => (M n).localConfiguration (c n) β) gb ⟨U', M'.frame β, Ab, Φb⟩)
    (hok : EventuallySmoothLocally (l : Filter ι) (fun n => (M n).localConfiguration (c n) α) U)
    (hcfg : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration (c n))
    (hmet : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget α) (fun n => (M n).frame α) (M'.frame α)) :
    ConvergesAfterGauge P (l : Filter ι) (fun n => (M n).localConfiguration (c n) α)
      (fun n y => gb n (𝒜.transition α β y) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition α β) y))
      ⟨U, M'.frame α, pullbackPotential Ab (𝒜.transition α β) (SpinGaugeMonoid.frameChange (B.liftedTransition α β)),
        fun y => P.quaternionMul (B.liftedTransition α β y).1 (Φb (𝒜.transition α β y))⟩ := by
  set ψ := 𝒜.transition α β with hψdef
  set K := B.liftedTransition α β with hK
  have hUα : U ⊆ 𝒜.chartTarget α := fun y hy => (hUo hy).1
  have hψs : ContDiffOn ℝ ∞ ψ U := (M'.isTransition α β).isLocalIsometry.contDiffOn.mono hUo
  have hU' : IsOpen U' := hB.tendsto_frame.isOpen
  have hLA : ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (SpinGaugeMonoid.frameChange K y) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))) U := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    exact ((Fact.out : FieldStrengthPullbackNaturality) r s (M'.frame α) (M'.frame β) U (𝒜.chartTarget β) ψ (SpinGaugeMonoid.frameChange K) (fun _ => w)
      (frame_isSmoothOn_mono (M'.frame_isSmoothOn α) hU hUα) (M'.frame_isSmoothOn β) hψs
      (fun y hy => (M'.isTransition α β).isLocalIsometry.mapsTo (hUo hy))
      (fun y hy => (M'.isTransition α β).isLocalIsometry.fderiv_comp_frame_eq y (hUo hy)) contDiffOn_const).1
  have hLΦ : ContDiffOn ℝ ∞ (fun y => P.quaternionMul (K y).1) U :=
    P.quaternionMul.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn ((B.contDiffOn_liftedTransition α β).mono hUo))
  refine ⟨frame_isSmoothOn_mono (M'.frame_isSmoothOn α) hU hUα, hok, ?_, tendstoSmoothLocally_mono hmet hU hUα, ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ1, hρ1, hu⟩ := hB.eventuallyUnitaryLocally (ψ x) (hm hx)
    obtain ⟨ρ, hρ, hsub, hmap⟩ :=
      exists_ball_subset_mapsTo_ball hU hx (hψs.continuousOn.continuousAt (hU.mem_nhds hx)) hρ1
    exact ⟨ρ, hρ, hu.mono fun n hn => isSmoothUnitaryOn_comp_transition_mul_star hn (hψs.mono hsub) hmap (hsub.trans hUo)⟩
  · have h1 := tendstoSmoothLocally_pullback (l := l) hU hψs hm hLA hB.tendsto_potential
    refine tendstoSmoothLocally_congr_locally h1 fun x hx => ?_
    obtain ⟨ρ1, hρ1, hu⟩ := hB.eventuallyUnitaryLocally (ψ x) (hm hx)
    obtain ⟨ρ2, hρ2, hok2⟩ := hB.eventuallySmoothLocally (ψ x) (hm hx)
    obtain ⟨ρ3, hρ3, hb3⟩ := Metric.isOpen_iff.1 hU' (ψ x) (hm hx)
    have hρb : 0 < min ρ1 (min ρ2 ρ3) := lt_min hρ1 (lt_min hρ2 hρ3)
    have s1 : ball (ψ x) (min ρ1 (min ρ2 ρ3)) ⊆ ball (ψ x) ρ1 := ball_subset_ball (min_le_left _ _)
    have s2 : ball (ψ x) (min ρ1 (min ρ2 ρ3)) ⊆ ball (ψ x) ρ2 :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have s3 : ball (ψ x) (min ρ1 (min ρ2 ρ3)) ⊆ U' :=
      (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hb3
    obtain ⟨ρ, hρ, hsub, hmap⟩ :=
      exists_ball_subset_mapsTo_ball hU hx (hψs.continuousOn.continuousAt (hU.mem_nhds hx)) hρb
    refine ⟨ρ, hρ, ((hcfg.and hu).and hok2).mono fun n hn y hy => ?_⟩
    obtain ⟨⟨hc, hun⟩, hokn⟩ := hn
    have hVa : ball x ρ ⊆ 𝒜.overlap α β := hsub.trans hUo
    have heα := frame_isSmoothOn_mono ((M n).frame_isSmoothOn α) isOpen_ball (fun z hz => (hVa hz).1)
    have heβ := frame_isSmoothOn_mono ((M n).frame_isSmoothOn β) isOpen_ball (s3.trans hU'β)
    have hAβ : ContDiffOn ℝ ∞ ((c n).potential β) (ball (ψ x) (min ρ1 (min ρ2 ρ3))) := hokn.potential_contDiffOn.mono s2
    have hψb : ContDiffOn ℝ ∞ ψ (ball x ρ) := hψs.mono hsub
    have hpc := (Fact.out : FieldStrengthPullbackNaturality) r s ((M n).frame α) ((M n).frame β) (ball x ρ) _ ψ (SpinGaugeMonoid.frameChange K)
      ((c n).potential β) heα heβ hψb hmap (fun z hz => ((M n).isTransition α β).isLocalIsometry.fderiv_comp_frame_eq z (hVa hz)) hAβ
    have hkgU : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart K) (ball x ρ) :=
      ⟨(contDiffOn_gaugePart_liftedTransition α β).mono hVa, fun z hz => gaugePart_liftedTransition_mem_unitary α β (hVa hz)⟩
    have hgc := (Fact.out : CurvatureGaugeCovariant) r s ((M n).frame α) (ball x ρ) (pullbackPotential ((c n).potential β) ψ (SpinGaugeMonoid.frameChange K))
      (SpinGaugeMonoid.gaugePart K) heα hpc.1 hkgU
    have hun' : IsSmoothUnitaryOn (gb n) (ball (ψ x) (min ρ1 (min ρ2 ρ3))) :=
      ⟨hun.contDiffOn.mono s1, fun z hz => hun.mem_unitary z (s1 hz)⟩
    have hg'U := isSmoothUnitaryOn_comp_transition_mul_star (B := B) hun' hψb hmap hVa
    have hev : (fun z => gb n (ψ z) * star (SpinGaugeMonoid.gaugePart K z) * SpinGaugeMonoid.gaugePart K z) =ᶠ[𝓝 y] (gb n ∘ ψ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => by
        show gb n (ψ z) * star (SpinGaugeMonoid.gaugePart K z) * SpinGaugeMonoid.gaugePart K z = gb n (ψ z)
        rw [mul_assoc, Unitary.star_mul_self_of_mem (gaugePart_liftedTransition_mem_unitary (B := B) α β (hVa hz)), mul_one]
    show gaugeTransform ((M n).frame α) (fun z => gb n (ψ z) * star (SpinGaugeMonoid.gaugePart K z)) ((c n).potential α) y =
      pullbackTensorMap (SpinGaugeMonoid.frameChange K y) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))
        (gaugeTransform ((M n).frame β) (gb n) ((c n).potential β) (ψ y))
    rw [gaugeTransform_congr_potential_apply _ _ (hc.isConnection.eq_transitionPotential α β y (hVa hy))]
    rw [show transitionPotential ((M n).frame α) (𝒜.transition α β) K ((c n).potential β) =
      gaugeTransform ((M n).frame α) (SpinGaugeMonoid.gaugePart K) (pullbackPotential ((c n).potential β) ψ (SpinGaugeMonoid.frameChange K)) from rfl]
    rw [hgc.2.2.2.1 _ hg'U hy, gaugeTransform_congr_gauge_of_eventuallyEq _ _ hev]
    exact (hpc.2.2.2 (gb n) hun'.contDiffOn hy).symm
  · have h1 := tendstoSmoothLocally_pullback (l := l) hU hψs hm hLΦ hB.tendsto_spinor
    refine tendstoSmoothLocally_congr_locally h1 fun x hx => ?_
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ρ, hρ, hcfg.mono fun n hn y hy => ?_⟩
    have hyo := hUo (hb hy)
    have hsec := hn.isSmoothSection.2 α β y hyo
    have hu : star (K y).2.2 * (K y).2.2 = 1 := Unitary.star_mul_self_of_mem (gaugePart_liftedTransition_mem_unitary α β hyo)
    show P.groupAction (gb n (ψ y) * star (SpinGaugeMonoid.gaugePart K y)) ((c n).matterField α y) =
      P.quaternionMul (K y).1 (P.groupAction (gb n (ψ y)) ((c n).matterField β (ψ y)))
    rw [hsec]
    simp only [LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, SpinGaugeMonoid.gaugePart]
    have e1 : P.groupAction (gb n (ψ y)) * P.groupAction (star (K y).2.2) * (P.quaternionMul (K y).1 * P.groupAction (K y).2.2) =
        P.quaternionMul (K y).1 * P.groupAction (gb n (ψ y)) := by
      rw [mul_assoc, ← mul_assoc (P.groupAction (star (K y).2.2)), hP.groupAction_commute_quaternionMul (star (K y).2.2), mul_assoc,
        ← hP.groupAction_mul, hu, hP.groupAction_one, mul_one, hP.groupAction_commute_quaternionMul]
    rw [hP.groupAction_mul]
    exact congrArg (fun L : V →L[ℝ] V => L ((c n).matterField β (ψ y))) e1

end LimitBundleConstruction
end MonopoleEquations
