import MonopoleEquations.NeckSplicingLimits.VertexChartDensity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeInnerProductLimit

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {ι : Type} {l : Ultrafilter ι} {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {T : BubbleTree B p.numWords k}
  {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {zv : Fin T.numVertices → ι → RealFourSpace}
  {lam : Fin T.numVertices → ι → ℝ} {gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {κ : ℝ}

section
variable (hSet : StandingHypotheses 𝒟) (hT : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ)
  {ξ ξ₂ : ι → ThickenedTargetSpace 𝒜 V p.numWords} {ξ' ξ₂' : ThickenedTargetSpace 𝒜 V p.numWords} {ψ ψ₂ : Fin T.numVertices → RealFourSpace → V}
  (h1 : IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ ξ' ψ)
  (h2 : IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ₂ ξ₂' ψ₂)
include hSet hT h1 h2

theorem tendstoSmoothLocally_inner_chart [Fact TendstoSmoothLocallyClosureProperties] (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫)
      (fun x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) := by
  have hb := tendstoSmoothLocally_bilinear (h1.tendsto_base.1 a) (h2.tendsto_base.1 a) (innerSL ℝ (E := V))
  refine tendstoSmoothLocally_congr hb (fun x _ => rfl) fun x hx => ?_
  obtain ⟨ρ, hρ, hev⟩ := hT.bubbleTreeConvergence.tendstoModGaugeOffFinite.eventuallyUnitary a x hx
  exact ⟨ρ, hρ, hev.mono fun n hn y hy => (inner_groupAction_of_mem_unitary P hSet.isAdmissible (hn.mem_unitary y hy) _ _).symm⟩

theorem tendsto_spinorParameterInner_add_sum_integral [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact CokernelFamilyNeckBound] [Fact NeckEstimates] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact SubtreeMassConcentration] [Fact IntegralLimitWithAtoms] :
    Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ₂ n)) l
      (𝓝 (ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) ξ' ξ₂' + ∑ v, ∫ y, ⟪ψ v y, ψ₂ v y⟫)) := by
  classical
  have hBA : HasAssociatedBundleCocycles := (‹Fact HasAssociatedBundleCocycles›).out
  have hCA : HasSmoothSectionCalculus := (‹Fact HasSmoothSectionCalculus›).out
  have hB0 : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := hBA (TransitionCocycle.trivial 𝒜 ℝ) hSet.isAdmissible
  have hB1 : T.bundle.1.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := hBA (TransitionCocycle.trivial 𝒜 ℝ) hSet.isAdmissible
  have hCF' : 𝒜.IsContinuous fun a x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫ :=
    (hCA (𝒟.metric T.configuration.time).frameGeometry T.bundle.1.negativeActionCocycle T.bundle.1.negativeActionCocycle).isSmooth_inner hB1.negativeActionCocycle_isOrthogonalCocycle h1.mem_chiralAdjointSolutionSet.1.1.1 h2.mem_chiralAdjointSolutionSet.1.1.1 |>.1
  have hCF : ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous fun a x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫ := by
    filter_upwards [h1.isBoundedChiralAdjointFamily, h2.isBoundedChiralAdjointFamily] with n hn hn2
    exact (hCA (𝒟.metric T.configuration.time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmooth_inner hB0.negativeActionCocycle_isOrthogonalCocycle hn.1.1.1 hn2.1.1.1 |>.1
  have hunif : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn
      (fun n => (fun n a x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫) n a) (fun x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) l K :=
    fun a K hK hKc => (tendstoUniformlyOn_and_eventually_contDiffOn (tendstoSmoothLocally_inner_chart hSet hT h1 h2 a) hK hKc).1
  have hIS := ((Fact.out : IntegralLimitWithAtoms) r s V X P 𝒜 B 𝒟.metric hSet.isAdmissible 𝒟.isSmoothFamily_metric ι l (fun n => (z n).time) T.configuration.time S
    (fun n a x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫) (fun a x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) hT.bubbleTreeConvergence.tendstoModGaugeOffFinite.tendsto_time hCF' hCF
    hunif).1 _ (massConcentratesAt_of_mem_atoms hSet hT h1 h2)
  have e1 : Tendsto (fun n => ⟪(ξ n).2.1, (ξ₂ n).2.1⟫) l (𝓝 ⟪ξ'.2.1, ξ₂'.2.1⟫) :=
    ((continuous_fst.tendsto _).comp h1.tendsto_base.2).inner ((continuous_fst.tendsto _).comp h2.tendsto_base.2)
  have e2 : Tendsto (fun n => ⟪(ξ n).2.2, (ξ₂ n).2.2⟫) l (𝓝 ⟪ξ'.2.2, ξ₂'.2.2⟫) :=
    ((continuous_snd.tendsto _).comp h1.tendsto_base.2).inner ((continuous_snd.tendsto _).comp h2.tendsto_base.2)
  have hl := (hIS.add e1).add e2
  rw [sum_atoms_sum_ite_eq_sum hT] at hl
  have he1 : (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.frame = (T.bundle.metric 𝒟.metric T.configuration.time).frame := rfl
  have he2 : (T.bundle.metric 𝒟.metric T.configuration.time).frame = (𝒟.metric T.configuration.time).frame := rfl
  have he3 : (𝒟.metric T.configuration.time).frame = (𝒟.metric T.configuration.time).frameGeometry.frame := rfl
  have hg : (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (fun a x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) =
      (𝒟.metric T.configuration.time).frameGeometry.integral (fun a x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) :=
    integral_eq_of_frame_eq _ _ (he1.trans (he2.trans he3)) _
  have key : ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) ξ' ξ₂' + ∑ v, ∫ y, ⟪ψ v y, ψ₂ v y⟫ =
      (((𝒟.metric T.configuration.time).frameGeometry.integral fun a x => ⟪ξ'.1 a x, ξ₂'.1 a x⟫) + ∑ v, ∫ y, ⟪ψ v y, ψ₂ v y⟫) +
        ⟪ξ'.2.1, ξ₂'.2.1⟫ + ⟪ξ'.2.2, ξ₂'.2.2⟫ := by
    unfold ThickeningChoice.spinorParameterInner; rw [hg]; ring
  rw [key]
  exact hl
end

end BubbleTreeInnerProductLimit

theorem cokernelInnerConvergesToSum [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact CokernelFamilyNeckBound] [Fact NeckEstimates] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact SubtreeMassConcentration] [Fact IntegralLimitWithAtoms] : CokernelInnerConvergesToSum := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT ξ ξ' ψ ξ₂ ξ₂' ψ₂ h1 h2
  exact BubbleTreeInnerProductLimit.tendsto_spinorParameterInner_add_sum_integral hSet hT h1 h2

instance instFactSpinorComponentConvergence
    [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact CokernelFamilyNeckBound] [Fact NeckEstimates] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact SubtreeMassConcentration] [Fact IntegralLimitWithAtoms] : Fact CokernelInnerConvergesToSum := ⟨cokernelInnerConvergesToSum⟩

end MonopoleEquations
