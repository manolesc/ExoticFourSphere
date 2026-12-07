import MonopoleEquations.BubblingCompactness.GaugeActionSmoothLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {ι : Type} {l : Ultrafilter ι}

theorem continuousOn_transition (a b : Fin 𝒜.numCharts) : ContinuousOn (𝒜.transition a b) (𝒜.overlap a b) :=
  (𝒜.chart b).continuousOn.comp ((𝒜.chart a).continuousOn_symm.mono inter_subset_left) fun _ hx => hx.2

theorem liftedTransition_eq_of_sameSpinPart {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B₁ B₂) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    B₂.liftedTransition a b x = ((B₁.liftedTransition a b x).1, (B₁.liftedTransition a b x).2.1, SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x) := by
  obtain ⟨h1, h2⟩ := h a b x hx
  exact Prod.ext h1 (Prod.ext h2 rfl)

theorem exists_section_tendsto_of_chartwise_tendsto [Fact TendstoSmoothLocallyProperties] (hP : P.IsQuaternionicUnitary) {Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}
    (hGs : Continuous Gp) (hGp : ∀ g u, Gp g u = P.positiveGaugeAction g u) (M : ℝ → CompatibleMetric B) (Bn : ι → B.EquivalentOffFinite)
    (tn : ι → ℝ) (cn : ι → Configuration 𝒜 r s V) (B' : B.EquivalentOffFinite) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X)
    (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hRC : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hval : B'.1.positiveFieldCocycle.IsOrthogonalCocycle) (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hsec : ∀ᶠ i in (l : Filter ι), u i ∈ (Bn i).1.positiveFieldCocycle.smoothSections)
    (hF : ∀ a, ∃ F : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ F (𝒜.chartTarget a) ∧
      TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun i x => P.positiveGaugeAction (g i a x) (u i a x)) F) :
    ∃ v ∈ B'.1.positiveFieldCocycle.smoothSections, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction u v := by
  classical
  choose F hFs hFc using hF
  have hvU : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.indicatorTarget F a x = F a x := fun a x hx => indicator_of_mem hx _
  refine ⟨𝒜.indicatorTarget F, ⟨⟨fun a => (hFs a).congr fun x hx => hvU a x hx, ?_⟩,
    fun a x hx => indicator_of_notMem hx _⟩,
    fun a => tendstoSmoothLocally_congr (hFc a) fun x hx => (hvU a x hx.1).symm⟩
  intro a b x hx
  rw [hvU a x (overlap_subset_chartTarget 𝒜 a b hx), hvU b _ (transition_mem_chartTarget 𝒜 hx)]
  have hcomp : EqOn (F a) (fun x => B'.1.positiveFieldCocycle a b x (F b (𝒜.transition a b x))) (𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a) := by
    rintro x ⟨hxo, hxS⟩
    have hy := transition_mem_chartTargetOver_compl 𝒜 hxo hxS
    obtain ⟨ρ, hρ, hun⟩ := hRC.eventuallyUnitary b _ hy
    have hev : ∀ᶠ i in (l : Filter ι), g i b (𝒜.transition a b x) ∈ unitary (GaugeAmbientAlgebra r s) ∧
        u i a x = deformationDomainTransition P ((B.liftedTransition a b x).1, (B.liftedTransition a b x).2.1, SpinGaugeMonoid.gaugePart ((Bn i).1.liftedTransition a b) x) (u i b (𝒜.transition a b x)) := by
      filter_upwards [hun, hsec] with i hi hsi
      refine ⟨hi.mem_unitary _ (mem_ball_self hρ), ?_⟩
      rw [hsi.1.2 a b x hxo, positiveFieldCocycle_eq, liftedTransition_eq_of_sameSpinPart (Bn i).2.1 hxo]
    have := limit_eq_transitionAction_of_tendsto hP hGs hGp _ _ (fun i => g i a x) (fun i => g i b (𝒜.transition a b x))
      (fun i => SpinGaugeMonoid.gaugePart ((Bn i).1.liftedTransition a b) x) (fun i => u i a x) (fun i => u i b (𝒜.transition a b x))
      ((hFc a).tendsto hxS) ((hFc b).tendsto hy) ((hRC.tendsto_transition a b).tendsto ⟨hxo, hxS⟩) hev
    rw [this]; show _ = B'.1.positiveFieldCocycle a b x _
    rw [positiveFieldCocycle_eq, liftedTransition_eq_of_sameSpinPart B'.2.1 hxo]
  have hc1 : ContinuousOn (F a) (𝒜.overlap a b) := (hFs a).continuousOn.mono (overlap_subset_chartTarget 𝒜 a b)
  have hc2 : ContinuousOn (fun x => B'.1.positiveFieldCocycle a b x (F b (𝒜.transition a b x))) (𝒜.overlap a b) :=
    (hval.contDiffOn a b).continuousOn.clm_apply
      ((hFs b).continuousOn.comp (continuousOn_transition a b) fun _ h => transition_mem_chartTarget 𝒜 h)
  exact hcomp.of_subset_closure hc1 hc2 inter_subset_left (overlap_subset_closure_inter_chartTargetOver_compl 𝒜 S.finite_toSet a b) hx

end LocalConfigurationLimit
end MonopoleEquations
