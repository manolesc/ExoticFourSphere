import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExponentialDenseExtension
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeGroupExponential

theorem snd_snd_mem_unitary {r s : ℕ} {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.2⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem mem_gaugeGroup_of_mem_closure (hG : 𝒟.IsGeometric 𝒮) (m : ℕ) (ev : Fin 𝒜.numCharts → RealFourSpace → 𝒮.algebraScale.CompletedLevel m →L[ℝ] FibreAlgebra r s V)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (𝒮.algebraScale.toCompletedLevel m u) = u.1 a x)
    (Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s) (hLg : ∀ w, Lg w = w.gaugePart)
    (hmkg : ∀ g a p q, (FibreAlgebra.mk g a p q : FibreAlgebra r s V).gaugePart = g)
    (hstarg : ∀ w : FibreAlgebra r s V, w.star.gaugePart = star w.gaugePart)
    (hcpt : IsCompact (P.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))))
    (hform : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ w, B.fibreAlgebraCocycle a b x w =
      ((FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)).mul w).mul
        (FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)).star)
    (g : B.fibreAlgebraCocycle.smoothSections) (hg : 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup)) : g ∈ 𝒮.gaugeGroup := by
  have mul_g : ∀ w w' : FibreAlgebra r s V, (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := fun w w' => hmkg _ _ _ _
  have tup_g : ∀ h, (P.gaugeToFibreAlgebra h).gaugePart = h := fun h => hmkg _ _ _ _
  have hK : IsClosed (P.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))) := hcpt.isClosed
  have hS := isClosed_setOf_forall_eval_mem 𝒮.algebraScale m ev _ hK
  have hsub : 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup ⊆
      {y | ∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y ∈ P.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))} := by
    rintro _ ⟨h, hh, rfl⟩ a x hx
    obtain ⟨g', hg', hg'e⟩ := (hG.mem_gaugeGroup_iff h).1 hh
    rw [hev a x hx, hg'e a x hx]
    exact ⟨_, hg'.mem_unitary a x hx, rfl⟩
  have hcl := (hS.closure_subset_iff.2 hsub) hg
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (g.1 a x).gaugePart ∈ unitary (GaugeAmbientAlgebra r s) ∧ P.gaugeToFibreAlgebra (g.1 a x).gaugePart = g.1 a x := by
    intro a x hx
    obtain ⟨h, hu, he⟩ := hcl a x hx
    rw [hev a x hx] at he
    rw [← he, tup_g]
    exact ⟨hu, rfl⟩
  have hgs := (show B.fibreAlgebraCocycle.IsSmoothSection g.1 ∧ _ from g.2).1
  refine (hG.mem_gaugeGroup_iff g).2 ⟨fun a x => (g.1 a x).gaugePart, ⟨?_, fun a x hx => (hpt a x hx).1, ?_⟩,
    fun a x hx => (hpt a x hx).2.symm⟩
  · intro a
    have h1 : ContDiffOn ℝ ∞ (fun x => Lg (g.1 a x)) (𝒜.chartTarget a) := Lg.contDiff.comp_contDiffOn (hgs.1 a)
    simpa only [hLg] using h1
  · intro a b x hx
    have hsec := hgs.2 a b x hx
    rw [hform a b x hx] at hsec
    have hT : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
    have e1 := congrArg FibreAlgebra.gaugePart hsec
    rw [mul_g, mul_g, hstarg, hmkg] at e1
    show (g.1 a x).gaugePart * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * (g.1 b (𝒜.transition a b x)).gaugePart
    rw [e1]
    simp only [mul_assoc, Unitary.star_mul_self_of_mem hT, mul_one]

theorem exp_mem_image_gaugeGroup (hG : 𝒟.IsGeometric 𝒮) (hE : ContinuousExtensionProperties) (m : ℕ) (ev : Fin 𝒜.numCharts → RealFourSpace → 𝒮.algebraScale.CompletedLevel m →L[ℝ] FibreAlgebra r s V)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (𝒮.algebraScale.toCompletedLevel m u) = u.1 a x)
    (hinj : ∀ y, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y = 0) → y = 0)
    (hMk : ∀ f, B.fibreAlgebraCocycle.IsSmoothSection f → ∃ u : B.fibreAlgebraCocycle.smoothSections, 𝒜.EqOnTargets u.1 f)
    (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w')
    (hb : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (htup : ContDiff ℝ ∞ P.gaugeToFibreAlgebra)
    (hexp : ∀ ξ, NormedSpace.exp (L (P.infinitesimalToFibreAlgebra ξ)) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
    (hgexp : ∀ ξ : B.adjointCocycle.smoothSections, B.IsGaugeTransformation fun a x => NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ.1 a x)))
    (ξ : B.adjointCocycle.smoothSections) : 𝒮.expLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.infinitesimalEmbedding ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup := by
  have hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.mul g h).1 a x = L (g.1 a x) (h.1 a x) :=
    fun g h a x hx => by rw [hG.mul_apply g h a x hx, hL]
  have hgG := hgexp ξ
  obtain ⟨u, hu, hι⟩ := exists_smoothSection_of_eval_eq 𝒮.algebraScale m hE ev hev hinj hMk
    (fun a x => P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ.1 a x))))
    (fun a => htup.comp_contDiffOn (hgG.smooth a)) (𝒮.expLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.infinitesimalEmbedding ξ))) (fun a x hx => by
      unfold ScaledGaugeSystem.expLevel
      rw [eval_exp_bilinearExtension 𝒮.algebraScale m hE ev hev 𝒮.mul L hmul hb a x hx, hev a x hx, hev a x hx, hG.infinitesimalInclusion_apply ξ a x hx,
        hG.one_apply a x hx, hexp])
  exact ⟨u, (hG.mem_gaugeGroup_iff u).2 ⟨_, hgG, fun a x hx => hu a hx⟩, hι⟩

theorem exists_pos_mem_range_of_exp_mem_gaugeGroup (hG : 𝒟.IsGeometric 𝒮) (hE : ContinuousExtensionProperties) (m : ℕ) (ev : Fin 𝒜.numCharts → RealFourSpace → 𝒮.algebraScale.CompletedLevel m →L[ℝ] FibreAlgebra r s V)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (𝒮.algebraScale.toCompletedLevel m u) = u.1 a x)
    (hinj : ∀ y, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y = 0) → y = 0)
    (C : ℝ) (hC : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖ev a x‖ ≤ C)
    (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w')
    (hb : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) (ε0 : ℝ) (hε0 : 0 < ε0)
    (hlog : ∀ η : FibreAlgebra r s V, ‖η‖ < ε0 → ∀ g ∈ unitary (GaugeAmbientAlgebra r s),
      NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra g → η = P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart))
    (Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s) (hLg : ∀ w, Lg w = w.gaugePart)
    (Lj : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V) (hLj : ∀ ξ, Lj ξ = P.infinitesimalToFibreAlgebra ξ)
    (hbj : 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding) (hbjl : 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection) :
    ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
      η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding) := by
  have hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.mul g h).1 a x = L (g.1 a x) (h.1 a x) :=
    fun g h a x hx => by rw [hG.mul_apply g h a x hx, hL]
  have hD : 0 < max C 0 + 1 := by positivity
  refine ⟨ε0 / (max C 0 + 1), by positivity, fun η hη hmem => ?_⟩
  obtain ⟨h, hh, he⟩ := hmem
  obtain ⟨g, hg, hge⟩ := (hG.mem_gaugeGroup_iff h).1 hh
  refine mem_range_continuousExtension_of_eval_fixed 𝒮.algebraScale m hE 𝒮.infinitesimalScale ev hev hinj 𝒮.infinitesimalEmbedding 𝒮.infinitesimalGaugeProjection hbj hbjl (Lj ∘L InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L Lg) ?_ η ?_
  · intro u a x hx
    rw [hG.infinitesimalInclusion_apply _ a x hx, hG.infinitesimalGaugeProjection_apply u a x hx]
    simp only [ContinuousLinearMap.comp_apply, hLj, hLg]
  · intro a x hx
    have hnorm : ‖ev a x η‖ < ε0 := by
      have h1 : ‖ev a x‖ ≤ max C 0 + 1 :=
        (hC a x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      calc ‖ev a x η‖ ≤ ‖ev a x‖ * ‖η‖ := (ev a x).le_opNorm η
        _ ≤ (max C 0 + 1) * ‖η‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < (max C 0 + 1) * (ε0 / (max C 0 + 1)) := mul_lt_mul_of_pos_left hη hD
        _ = ε0 := by field_simp
    have e1 := eval_exp_bilinearExtension 𝒮.algebraScale m hE ev hev 𝒮.mul L hmul hb a x hx η (𝒮.algebraScale.toCompletedLevel m 𝒮.one)
    have h1 : ev a x (𝒮.algebraScale.toCompletedLevel m 𝒮.one) = FibreAlgebra.mk 1 1 1 1 := (hev a x hx 𝒮.one).trans (hG.one_apply a x hx)
    have he2 : P.gaugeToFibreAlgebra (g a x) = NormedSpace.exp (L (ev a x η)) (FibreAlgebra.mk 1 1 1 1) :=
      calc P.gaugeToFibreAlgebra (g a x) = h.1 a x := (hge a x hx).symm
        _ = ev a x (𝒮.algebraScale.toCompletedLevel m h) := (hev a x hx h).symm
        _ = ev a x (𝒮.expLevel m η) := congrArg (ev a x) he
        _ = NormedSpace.exp (L (ev a x η)) (ev a x (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) := e1
        _ = NormedSpace.exp (L (ev a x η)) (FibreAlgebra.mk 1 1 1 1) :=
          congrArg (fun w => NormedSpace.exp (L (ev a x η)) w) h1
    have := hlog (ev a x η) hnorm (g a x) (hg.mem_unitary a x hx) he2.symm
    simp only [ContinuousLinearMap.comp_apply, hLj, hLg]
    exact this
end
end AtlasGaugeGroupExponential

end MonopoleEquations
