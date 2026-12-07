import MonopoleEquations.NeckSplicingLimits.BoundedSolutionChartLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open BoundedSolutionChartLimit in
theorem cokernelFamilyConvergesOnBase [Fact LocalLimitOffFinite] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact TendstoSmoothLocallyClosureProperties] [Fact FieldEquationTransitionCovariance]
    [Fact ConnectionTransitionCovariance] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact LimitIsSmoothSection] :
    CokernelFamilyConvergesOnBase := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT ξ hξ
  classical
  have hP : P.IsQuaternionicUnitary := hSet.isAdmissible
  have hMA := @Fact.out IntegralPropertiesHold _
  have hL := hT.isSolutionFamilyLimit
  have hR := hL.tendstoModGauge
  have hbd : ∀ᶠ n in (l : Filter ι), ‖(ξ n).2‖ ≤ 1 := by
    filter_upwards [hξ] with n hn
    have hip := hn.2
    have h0 := (hMA (𝒟.metric (z n).time).frameGeometry).integral_nonneg (f := fun b x => ‖(ξ n).1 b x‖ ^ 2)
      (fun b x _ => sq_nonneg _)
    simp only [ThickeningChoice.spinorParameterInner, real_inner_self_eq_norm_sq] at hip
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg ‖(ξ n).2.1‖, sq_nonneg ‖(ξ n).2.2‖, norm_nonneg (ξ n).2.1,
        norm_nonneg (ξ n).2.2]
  obtain ⟨c2, hc2⟩ := exists_tendsto_of_eventually_norm_le l (fun n => (ξ n).2) 1 hbd
  have hch := fun a => exists_chart_limit_of_boundedSolutionFamily hP hB 𝒟 p hT.thickening_isAdmissible l z T.bundle T.configuration S g m κ hL hT.isJetBoundedFamily ξ hξ c2 hc2 a
  choose u' hu'sm hu'conv hu'eq using hch
  let ξ1 : 𝒜.LocalFamily V := fun a => (𝒜.chartTarget a).indicator (u' a)
  have hEq : ∀ a, EqOn (ξ1 a) (u' a) (𝒜.chartTarget a) := fun a x hx => indicator_of_mem hx _
  have hsc : TendstoSectionsModGauge (l : Filter ι) S g (fun h w => P.groupAction h w) (fun n => (ξ n).1) ξ1 := by
    intro a
    exact tendstoSmoothLocally_congr l (hu'conv a) (fun x hx => hEq a hx.1)
      (fun x _ => ⟨1, one_pos, Eventually.of_forall fun n y _ => rfl⟩)
  obtain ⟨⟨-, -, -, -, horthM, -⟩, -, ⟨-, -, -, hgM, -⟩, -⟩ :=
    (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hξsmooth : 𝒜.IsSmooth ξ1 := fun a => (hu'sm a).congr (hEq a)
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration := by
    filter_upwards [hT.isJetBoundedFamily] with n hn
    exact ⟨hn.2.1, hn.1.isSmoothConfiguration⟩
  have hsmn : ∀ᶠ n in (l : Filter ι), (B.associatedCocycle P.negativeAction).IsSmoothSection ((ξ n).1) := by
    filter_upwards [hξ] with n hn
    exact hn.1.1.1
  have hsc' : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.negativeAction) (fun n => (ξ n).1) ξ1 := by
    rw [hgM]; exact hsc
  have hsecl := (Fact.out : LimitIsSmoothSection) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
    (fun n => (z n).time) (fun n => (z n).configuration) T.bundle T.configuration.time T.configuration.configuration S g hR hev V P.negativeAction horthM
    (fun n => (ξ n).1) ξ1 hsmn hξsmooth hsc'
  refine ⟨(ξ1, c2), ⟨⟨hsecl.1, fun a x hx => indicator_of_notMem hx _⟩, fun a x hx => ?_⟩, hsc, hc2⟩
  have hnx : ξ1 a =ᶠ[𝓝 x] u' a :=
    Filter.eventually_of_mem ((𝒜.chart a).open_target.mem_nhds hx) (fun y hy => hEq a hy)
  rw [chiralOperatorAdjoint_congr_of_eventuallyEq _ _ hnx]
  exact hu'eq a x hx

instance instFactCokernelFamilyRootConvergence
    [Fact LocalLimitOffFinite] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact TendstoSmoothLocallyClosureProperties] [Fact FieldEquationTransitionCovariance]
    [Fact ConnectionTransitionCovariance] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact LimitIsSmoothSection] :
    Fact CokernelFamilyConvergesOnBase := ⟨cokernelFamilyConvergesOnBase⟩

end MonopoleEquations
