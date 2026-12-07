import MonopoleEquations.BubblingCompactness.TransitionGaugeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitBundleConstruction

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type} {l : Ultrafilter ι} {M : ι → CompatibleMetric B} {M' : CompatibleMetric B}
  {c : ι → Configuration 𝒜 r s V} {S : Set X} {𝒜' : FiniteAtlas X} {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  {g : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s} {c' : Configuration 𝒜' r s V}

theorem chart_symm_not_mem_of_mem_overlap_of_ne (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') {a b : Fin 𝒜'.numCharts} (hab : a ≠ b)
    {x : RealFourSpace} (hx : x ∈ 𝒜'.overlap a b) : (𝒜'.chart a).symm x ∉ S := fun hp =>
  hab (H.chart_eq_of_mem_singularSet _ hp a b ((𝒜'.chart a).map_target hx.1) hx.2)

theorem overlap_subset_chartTargetOver_compl_of_ne (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') {a b : Fin 𝒜'.numCharts} (hab : a ≠ b) :
    𝒜'.overlap a b ⊆ 𝒜'.chartTargetOver Sᶜ a := fun _ hx => ⟨hx.1, chart_symm_not_mem_of_mem_overlap_of_ne H hab hx⟩

theorem transition_mem_chartTargetOver_compl_of_chartSymm_mem {a b : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜'.overlap a b) (hS : (𝒜'.chart a).symm x ∈ Sᶜ) :
    𝒜'.transition a b x ∈ 𝒜'.chartTargetOver Sᶜ b := by
  refine ⟨(𝒜'.chart b).map_source hx.2, ?_⟩
  show (𝒜'.chart b).symm ((𝒜'.chart b) ((𝒜'.chart a).symm x)) ∈ Sᶜ
  rw [(𝒜'.chart b).left_inv hx.2]; exact hS

def liftedTransitionWithGaugeLimit (B : LiftedPrincipalBundle P 𝒜) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (a b : Fin 𝒜'.numCharts) (T : RealFourSpace → GaugeAmbientAlgebra r s) :
    RealFourSpace → SpinGaugeMonoid r s := fun x => ((B.liftedTransition (τ a) (τ b) x).1, (B.liftedTransition (τ a) (τ b) x).2.1, T x)

theorem exists_limit_transition_of_ne [Fact AtlasPropertiesHold] [Fact GaugeLimitsDifferByTransform] [Fact GaugeInvariantsConverge] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary)
    (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') {a b : Fin 𝒜'.numCharts} (hab : a ≠ b) :
    ∃ T : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn T (𝒜'.overlap a b) ∧
    TendstoSmoothLocally (l : Filter ι) (𝒜'.overlap a b)
      (fun n x => g a n x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) x * star (g b n (𝒜'.transition a b x))) T ∧
    (∀ x ∈ 𝒜'.overlap a b, c'.potential a x = transitionPotential (M'.frame (τ a)) (𝒜'.transition a b) (liftedTransitionWithGaugeLimit B τ a b T) (c'.potential b) x) ∧
    (∀ x ∈ 𝒜'.overlap a b, c'.matterField a x = P.positiveAction (liftedTransitionWithGaugeLimit B τ a b T x) (c'.matterField b (𝒜'.transition a b x))) := by
  have hA : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  have hψ := refines_transition_eq H.refines a b
  rw [hψ]
  have hU : IsOpen (𝒜'.overlap a b) := hA.isOpen_overlap a b
  have hUS := overlap_subset_chartTargetOver_compl_of_ne H hab
  have h1 := ((Fact.out : GaugeInvariantsConverge) r s V P (fun _ => 1) hP ι l _ _ _ (H.convergesAfterGauge a)).2.2.1 _ hUS hU
  have hm : MapsTo (𝒜.transition (τ a) (τ b)) (𝒜'.overlap a b) (𝒜'.chartTargetOver Sᶜ b) := fun x hx => by
    rw [← hψ]; exact transition_mem_chartTargetOver_compl_of_chartSymm_mem hx (chart_symm_not_mem_of_mem_overlap_of_ne H hab hx)
  have h2 := convergesAfterGauge_pullback_transition hP hU (refines_overlap_subset H.refines a b) (fun x hx => refines_chartTarget_subset H.refines b hx.1) hm
    (H.convergesAfterGauge b) (fun x hx => (H.convergesAfterGauge a).eventuallySmoothLocally x (hUS hx)) H.globalCompactnessHypotheses.eventually_isSmoothConfiguration (H.globalCompactnessHypotheses.frame_tendstoSmoothLocally (τ a))
  obtain ⟨t, ht, hc, hAe, hΦe⟩ :=
    (Fact.out : GaugeLimitsDifferByTransform) r s V P (fun _ => 1) hP ι l _ _ _ _ _ _ _ _ _ h1 h2
  refine ⟨t, ht, hc.congr_of_forall_eq (fun n x => ?_) (fun _ => rfl), fun x hx => hAe hx, fun x hx => ?_⟩
  · show g a n x * star (g b n (𝒜.transition (τ a) (τ b) x) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) x)) = _
    rw [star_mul, star_star, mul_assoc]
  · rw [show c'.matterField a x = P.groupAction (t x) (P.quaternionMul (B.liftedTransition (τ a) (τ b) x).1 (c'.matterField b (𝒜.transition (τ a) (τ b) x))) from hΦe hx]
    show P.groupAction (t x) (P.quaternionMul _ _) = (P.quaternionMul _ * P.groupAction (t x)) _
    rw [← hP.groupAction_commute_quaternionMul]; rfl

theorem isLimitTransition_gaugePart_self [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TransitionGroupoidLaws] (hP : P.IsQuaternionicUnitary)
    (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') (a : Fin 𝒜'.numCharts) :
    IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ a))) (𝒜'.overlap a a) ∧
    TendstoSmoothLocally (l : Filter ι) (𝒜'.overlap a a ∩ 𝒜'.chartTargetOver Sᶜ a)
      (fun n x => g a n x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ a)) x * star (g a n (𝒜'.transition a a x)))
      (SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ a))) ∧
    (∀ x ∈ 𝒜'.overlap a a, c'.potential a x = transitionPotential (M'.frame (τ a)) (𝒜'.transition a a) (B.liftedTransition (τ a) (τ a)) (c'.potential a) x) ∧
    (∀ x ∈ 𝒜'.overlap a a, c'.matterField a x = P.positiveAction (B.liftedTransition (τ a) (τ a) x) (c'.matterField a (𝒜'.transition a a x))) := by
  have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  have hBd : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (@Fact.out HasAssociatedBundleCocycles _) (TransitionCocycle.trivial 𝒜 ℝ) hP
  have hTC : TransitionGroupoidLaws := Fact.out
  have hov := refines_overlap_subset H.refines a a
  have hopen : IsOpen (𝒜'.overlap a a ∩ 𝒜'.chartTargetOver Sᶜ a) :=
    (hA'.isOpen_overlap a a).inter (hA'.isOpen_chartImage _ H.globalCompactnessHypotheses.finite_singularSet.isClosed.isOpen_compl a)
  have hunit : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ a))) (𝒜'.overlap a a) :=
    ⟨(contDiffOn_gaugePart_liftedTransition _ _).mono hov, fun x hx => gaugePart_liftedTransition_mem_unitary _ _ (hov hx)⟩
  have hψx : ∀ x ∈ 𝒜'.overlap a a, 𝒜'.transition a a x = x := fun x hx =>
    hA'.transition_self a x (hA'.overlap_subset a a hx)
  have hker : ∀ x ∈ 𝒜'.overlap a a, ∃ z, P.IsIneffectiveCentral z ∧ ∀ᶠ y in 𝓝 x, B.liftedTransition (τ a) (τ a) y = z := fun x hx =>
    hBd.exists_isIneffectiveCentral_liftedTransition_self _ x (hov hx).1
  have h1 : leftRightMulCLM (1 : ℍ) 1 = 1 := by simpa using (hTC.isIneffectiveCentral_group hP).1.2.2.1
  refine ⟨hunit, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine tendstoSmoothLocally_congr_locally (tendstoSmoothLocally_const hopen (hunit.contDiffOn.mono inter_subset_left)) fun x hx => ?_
    obtain ⟨z, hz, hev⟩ := hker x hx.1
    obtain ⟨ρ1, hρ1, hu⟩ := (H.convergesAfterGauge a).eventuallyUnitaryLocally x hx.2
    obtain ⟨ρ2, hρ2, hb2⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨ρ3, hρ3, hb3⟩ := Metric.isOpen_iff.1 hopen x hx
    refine ⟨min ρ1 (min ρ2 ρ3), lt_min hρ1 (lt_min hρ2 hρ3), hu.mono fun n hn y hy => ?_⟩
    have hy1 : y ∈ ball x ρ1 := ball_subset_ball (min_le_left _ _) hy
    have hy2 : y ∈ ball x ρ2 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have hy3 : y ∈ 𝒜'.overlap a a ∩ 𝒜'.chartTargetOver Sᶜ a :=
      hb3 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    show g a n y * (B.liftedTransition (τ a) (τ a) y).2.2 * star (g a n (𝒜'.transition a a y)) = (B.liftedTransition (τ a) (τ a) y).2.2
    rw [hψx y hy3.1, hb2 y hy2, ← commute_of_isIneffectiveCentral hz, mul_assoc,
      Unitary.mul_star_self_of_mem (hn.mem_unitary y hy1), mul_one]
  · obtain ⟨z, hz, hev⟩ := hker x hx
    have hk := hTC.transition_eq_of_isIneffectiveCentral (e := M'.frame (τ a)) (ψ := id) (ψ' := 𝒜'.transition a a) (k := fun _ => 1)
      (k' := B.liftedTransition (τ a) (τ a)) (x := x) hP hz (hev.mono fun y hy => by rw [hy, mul_one]) (hψx x hx)
    rw [hk.1, transitionPotential_one _ _ _ h1]
  · obtain ⟨z, hz, hev⟩ := hker x hx
    have hk := hTC.transition_eq_of_isIneffectiveCentral (e := M'.frame (τ a)) (ψ := id) (ψ' := 𝒜'.transition a a) (k := fun _ => 1)
      (k' := B.liftedTransition (τ a) (τ a)) (x := x) hP hz (hev.mono fun y hy => by rw [hy, mul_one]) (hψx x hx)
    rw [hk.2.1, (hTC.action_mul hP).1, hψx x hx]; rfl

def IsLimitTransition (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') (a b : Fin 𝒜'.numCharts)
    (T : RealFourSpace → GaugeAmbientAlgebra r s) : Prop :=
  (a = b → T = SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b))) ∧ IsSmoothUnitaryOn T (𝒜'.overlap a b) ∧
  TendstoSmoothLocally (l : Filter ι) (𝒜'.overlap a b ∩ 𝒜'.chartTargetOver Sᶜ a)
    (fun n x => g a n x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) x * star (g b n (𝒜'.transition a b x))) T ∧
  (∀ x ∈ 𝒜'.overlap a b, c'.potential a x = transitionPotential (M'.frame (τ a)) (𝒜'.transition a b) (liftedTransitionWithGaugeLimit B τ a b T) (c'.potential b) x) ∧
  (∀ x ∈ 𝒜'.overlap a b, c'.matterField a x = P.positiveAction (liftedTransitionWithGaugeLimit B τ a b T x) (c'.matterField b (𝒜'.transition a b x)))

theorem exists_isLimitTransition [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TransitionGroupoidLaws] [Fact GaugeLimitsDifferByTransform] [Fact GaugeInvariantsConverge]
    [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary)
    (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c') (a b : Fin 𝒜'.numCharts) :
    ∃ T, IsLimitTransition H a b T := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨h1, h2, h3, h4⟩ := isLimitTransition_gaugePart_self hP H a
    exact ⟨_, fun _ => rfl, h1, h2, h3, h4⟩
  · obtain ⟨T, h1, h2, h3, h4⟩ := exists_limit_transition_of_ne hP H hab
    have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
    refine ⟨T, fun h => absurd h hab, h1, tendstoSmoothLocally_mono h2 ((hA'.isOpen_overlap a b).inter
      (hA'.isOpen_chartImage _ H.globalCompactnessHypotheses.finite_singularSet.isClosed.isOpen_compl a)) inter_subset_left, h3, h4⟩

end LimitBundleConstruction
end MonopoleEquations
