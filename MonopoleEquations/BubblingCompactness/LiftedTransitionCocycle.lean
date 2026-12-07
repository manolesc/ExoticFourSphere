import MonopoleEquations.BubblingCompactness.LimitTransitions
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

theorem liftedTransitionWithGaugeLimit_mul_eq_of_mul_eq [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    {T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s} (hT : ∀ a b, IsLimitTransition H a b (T a b))
    {a b d : Fin 𝒜'.numCharts} {y : RealFourSpace} (hab : y ∈ 𝒜'.overlap a b) (had : y ∈ 𝒜'.overlap a d)
    (hyS : y ∈ 𝒜'.chartTargetOver Sᶜ a) {z : SpinGaugeMonoid r s} (hz : ∀ k, z * k = k * z)
    (h : B.liftedTransition (τ a) (τ b) y * B.liftedTransition (τ b) (τ d) (𝒜.transition (τ a) (τ b) y) = z * B.liftedTransition (τ a) (τ d) y) :
    liftedTransitionWithGaugeLimit B τ a b (T a b) y * liftedTransitionWithGaugeLimit B τ b d (T b d) (𝒜'.transition a b y) = z * liftedTransitionWithGaugeLimit B τ a d (T a d) y := by
  have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  have hψ := refines_transition_eq H.refines a b
  have hy' : 𝒜'.transition a b y ∈ 𝒜'.overlap b d ∩ 𝒜'.chartTargetOver Sᶜ b := ⟨hA'.transition_mem_overlap_of_mem_inter a b d y ⟨hab, had⟩, transition_mem_chartTargetOver_compl_of_chartSymm_mem hab hyS.2⟩
  rw [← hψ] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun t : SpinGaugeMonoid r s => t.2.1) h
  have h3 := congrArg (fun t : SpinGaugeMonoid r s => t.2.2) h
  simp only [Prod.fst_mul, Prod.snd_mul] at h1 h2 h3
  refine Prod.ext h1 (Prod.ext h2 ?_)
  show T a b y * T b d (𝒜'.transition a b y) = z.2.2 * T a d y
  have hzc : ∀ u : GaugeAmbientAlgebra r s, z.2.2 * u = u * z.2.2 := fun u => by
    have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz (1, 1, u)); simpa using this
  have t1 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT a b).2.2.1 y ⟨hab, hyS⟩
  have t2 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT b d).2.2.1 _ hy'
  have t3 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT a d).2.2.1 y ⟨had, hyS⟩
  obtain ⟨ρ, hρ, hu⟩ := (H.convergesAfterGauge b).eventuallyUnitaryLocally _ hy'.2
  have hψψ : 𝒜'.transition b d (𝒜'.transition a b y) = 𝒜'.transition a d y := hA'.transition_transition a b d y hab
  have hev : ∀ᶠ n in (l : Filter ι),
      (g a n y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) y * star (g b n (𝒜'.transition a b y))) *
        (g b n (𝒜'.transition a b y) * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ b) (τ d)) (𝒜'.transition a b y) *
          star (g d n (𝒜'.transition b d (𝒜'.transition a b y)))) =
      z.2.2 * (g a n y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ d)) y * star (g d n (𝒜'.transition a d y))) := by
    filter_upwards [hu] with n hn
    have hs := Unitary.star_mul_self_of_mem (hn.mem_unitary _ (mem_ball_self hρ))
    rw [hψψ]
    calc _ = g a n y * (SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ b) (τ d)) (𝒜'.transition a b y)) *
          star (g d n (𝒜'.transition a d y)) := by
          rw [show ∀ p q u v w : GaugeAmbientAlgebra r s, p * q * star u * (u * v * w) = p * q * (star u * u) * v * w
            from fun p q u v w => by simp only [mul_assoc]]
          rw [hs, mul_one]; simp only [mul_assoc]
      _ = g a n y * (z.2.2 * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ d)) y) * star (g d n (𝒜'.transition a d y)) := by
          rw [show SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ b)) y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ b) (τ d)) (𝒜'.transition a b y) =
            z.2.2 * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ a) (τ d)) y from h3]
      _ = _ := by rw [← mul_assoc (g a n y), ← hzc]; simp only [mul_assoc]
  exact tendsto_nhds_unique ((t1.mul t2).congr' hev) (tendsto_const_nhds.mul t3)

theorem liftedTransitionWithGaugeLimit_self (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    {T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s} (hT : ∀ a b, IsLimitTransition H a b (T a b)) (a : Fin 𝒜'.numCharts) :
    liftedTransitionWithGaugeLimit B τ a a (T a a) = B.liftedTransition (τ a) (τ a) := by
  rw [(hT a a).1 rfl]; rfl

theorem eventually_liftedTransitionWithGaugeLimit_cocycle [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    {T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s} (hT : ∀ a b, IsLimitTransition H a b (T a b))
    (a b d : Fin 𝒜'.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜'.overlap a b ∩ 𝒜'.overlap a d) : ∃ z, P.IsIneffectiveCentral z ∧
    ∀ᶠ y in 𝓝 x, liftedTransitionWithGaugeLimit B τ a b (T a b) y * liftedTransitionWithGaugeLimit B τ b d (T b d) (𝒜'.transition a b y) = z * liftedTransitionWithGaugeLimit B τ a d (T a d) y := by
  have hA' : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  by_cases hS : (𝒜'.chart a).symm x ∈ S
  · obtain rfl : a = b := H.chart_eq_of_mem_singularSet _ hS a b ((𝒜'.chart a).map_target hx.1.1) hx.1.2
    obtain rfl : a = d := H.chart_eq_of_mem_singularSet _ hS a d ((𝒜'.chart a).map_target hx.1.1) hx.2.2
    rw [liftedTransitionWithGaugeLimit_self H hT, refines_transition_eq H.refines a a]
    exact B.exists_isIneffectiveCentral_mul_eq _ _ _ x ⟨refines_overlap_subset H.refines a a hx.1, refines_overlap_subset H.refines a a hx.2⟩
  · obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq _ _ _ x ⟨refines_overlap_subset H.refines a b hx.1, refines_overlap_subset H.refines a d hx.2⟩
    have hN : IsOpen (𝒜'.overlap a b ∩ 𝒜'.overlap a d ∩ 𝒜'.chartTargetOver Sᶜ a) :=
      ((hA'.isOpen_overlap a b).inter (hA'.isOpen_overlap a d)).inter
        (hA'.isOpen_chartImage _ H.globalCompactnessHypotheses.finite_singularSet.isClosed.isOpen_compl a)
    refine ⟨z, hz, ?_⟩
    filter_upwards [hev, hN.mem_nhds ⟨hx, hx.1.1, hS⟩] with y hy hyN
    exact liftedTransitionWithGaugeLimit_mul_eq_of_mul_eq H hT hyN.1.1 hyN.1.2 hyN.2 hz.2.1 hy

theorem exists_mem_mul_eq_of_hasCocycleDefectIn [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] (H : GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c')
    {T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s} (hT : ∀ a b, IsLimitTransition H a b (T a b))
    {K : Set (SpinGaugeMonoid r s)} (hK : B.HasCocycleDefectIn K) (a b d : Fin 𝒜'.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜'.overlap a b ∩ 𝒜'.overlap a d) : ∃ z ∈ K,
    liftedTransitionWithGaugeLimit B τ a b (T a b) x * liftedTransitionWithGaugeLimit B τ b d (T b d) (𝒜'.transition a b x) = z * liftedTransitionWithGaugeLimit B τ a d (T a d) x := by
  by_cases hS : (𝒜'.chart a).symm x ∈ S
  · obtain rfl : a = b := H.chart_eq_of_mem_singularSet _ hS a b ((𝒜'.chart a).map_target hx.1.1) hx.1.2
    obtain rfl : a = d := H.chart_eq_of_mem_singularSet _ hS a d ((𝒜'.chart a).map_target hx.1.1) hx.2.2
    rw [liftedTransitionWithGaugeLimit_self H hT, refines_transition_eq H.refines a a]
    exact hK _ _ _ x ⟨refines_overlap_subset H.refines a a hx.1, refines_overlap_subset H.refines a a hx.2⟩
  · have hxb := refines_overlap_subset H.refines a b hx.1
    have hxd := refines_overlap_subset H.refines a d hx.2
    obtain ⟨z, hzK, hzeq⟩ := hK _ _ _ x ⟨hxb, hxd⟩
    obtain ⟨z0, hz0, hev⟩ := B.exists_isIneffectiveCentral_mul_eq _ _ _ x ⟨hxb, hxd⟩
    have h0 := hev.self_of_nhds
    have hu := Unitary.mul_star_self_of_mem (B.liftedTransition_mem_unitary _ _ x hxd)
    have hzz : z = z0 := by
      calc z = z * B.liftedTransition (τ a) (τ d) x * star (B.liftedTransition (τ a) (τ d) x) := by rw [mul_assoc, hu, mul_one]
        _ = z0 * B.liftedTransition (τ a) (τ d) x * star (B.liftedTransition (τ a) (τ d) x) := by rw [← hzeq, h0]
        _ = z0 := by rw [mul_assoc, hu, mul_one]
    subst hzz
    exact ⟨z, hzK, liftedTransitionWithGaugeLimit_mul_eq_of_mul_eq H hT hx.1 hx.2 ⟨hx.1.1, hS⟩ hz0.2.1 hzeq⟩

end LimitBundleConstruction
end MonopoleEquations
