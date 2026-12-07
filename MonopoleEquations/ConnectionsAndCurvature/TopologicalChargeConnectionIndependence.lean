import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

namespace TopologicalChargeLocalVariation
variable {r s : ℕ}

theorem fieldStrength_congr_of_eventuallyEq {e : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A') :
    fieldStrength e A x = fieldStrength e A' x := by
  have hx : A x = A' x := h.eq_of_nhds
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => A' y j) := fun j =>
    h.mono fun y hy => by dsimp only; rw [hy]
  unfold fieldStrength
  simp only [hx, Frame.directionalDeriv_congr (hj _)]

theorem factorInner_zero_left (f : GaugeFactor r s) (η : InfinitesimalGaugeAlgebra r s) : factorInner f 0 η = 0 := by
  simp [factorInner]

theorem transgressionVectorField_eq_zero_of_eq_zero (f : GaugeFactor r s) (e : Frame) (A a : GaugePotential r s) (x : RealFourSpace) (h : a x = 0) :
    transgressionVectorField f e A a x = 0 := by
  unfold transgressionVectorField
  ext i
  simp [h, factorInner_zero_left]

end TopologicalChargeLocalVariation

namespace TopologicalChargeLocalVariation
variable {r s : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem topologicalCharge_add_cutoff_smul_eq (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} (hAtl : 𝒜.IsAdmissible) (hMeas : M.frameGeometry.IntegralProperties) (hMet : M.HasSmoothGaugeOperations t)
    (hCW : TopologicalChargeDensityTransgression) (hDiv : LocalDivergenceTheorem) {A0 : Fin 𝒜.numCharts → GaugePotential r s} (hA0 : M.IsConnection A0) {χ : X → ℝ}
    (hχs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (b : Fin 𝒜.numCharts) (hsupp : tsupport χ ⊆ (𝒜.chart b).source)
    {u : Fin 𝒜.numCharts → GaugePotential r s} (hu : ∀ a, ContDiffOn ℝ ∞ (u a) (𝒜.chartTarget a))
    (hA1 : M.IsConnection fun a y => A0 a y + χ ((𝒜.chart a).symm y) • u a y) (f : GaugeFactor r s) :
    M.topologicalCharge f (fun a y => A0 a y + χ ((𝒜.chart a).symm y) • u a y) = M.topologicalCharge f A0 := by
  have hc1 := hMet.isContinuous_topologicalChargeDensity hA1 f
  have hc0 := hMet.isContinuous_topologicalChargeDensity hA0 f
  let F : 𝒜.LocalFamily ℝ := fun a x => topologicalChargeDensity f (fieldStrength (M.frame a) (fun y => A0 a y + χ ((𝒜.chart a).symm y) • u a y) x) -
    topologicalChargeDensity f (fieldStrength (M.frame a) (A0 a) x)
  have hF : 𝒜.IsContinuous F := ⟨fun a c x hx => by
      have h1 := hc1.1 a c x hx; have h2 := hc0.1 a c x hx; simp only at h1 h2; simp only [F]; rw [h1, h2],
    fun a => (hc1.2 a).sub (hc0.2 a)⟩
  have hsub := hMeas.integral_sub hc1 hc0
  obtain ⟨hKc, hKU⟩ := hAtl.isCompact_image_chart b (tsupport χ) (isClosed_tsupport χ) hsupp
  have hv0 : ∀ a, ∀ p ∈ (𝒜.chart a).source, p ∉ tsupport χ →
      ∀ᶠ y in 𝓝 (𝒜.chart a p), χ ((𝒜.chart a).symm y) = 0 := by
    intro a p hpa hp
    have h1 : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
    have hc : ContinuousAt (𝒜.chart a).symm (𝒜.chart a p) := (𝒜.chart a).continuousAt_symm ((𝒜.chart a).map_source hpa)
    have h2 := hc.tendsto
    rw [(𝒜.chart a).left_inv hpa] at h2
    exact h2.eventually h1
  have hvs : ContDiffOn ℝ ∞ (fun y => χ ((𝒜.chart b).symm y) • u b y) (𝒜.chartTarget b) :=
    (hAtl.isSmooth_localize hχs b).smul (hu b)
  have hcw := hCW f (M.frame_isSmoothOn b) (hA0.smooth b) hvs
  have hint : M.frameGeometry.integral F = 0 := by
    rw [hMeas.int_eq_setIntegral_chart_of_isCompact b hF hKc hKU (fun p hp => ?_)]
    · rw [setIntegral_congr_fun (hAtl.isOpen_chartTarget b).measurableSet
        (g := fun x => divergence (M.frame b) (0 : Connection ℝ) (transgressionVectorField f (M.frame b) (A0 b)
          (fun y => χ ((𝒜.chart b).symm y) • u b y)) x * (M.frame b).volumeDensity x)
        (fun x hx => by simp only [F]; rw [hcw.2 x hx]; rfl)]
      refine hDiv (M.frame_isSmoothOn b) hKc hKU (hcw.1.of_le (by exact_mod_cast le_top)) (fun x hx hxK => ?_)
      apply transgressionVectorField_eq_zero_of_eq_zero
      have hn : (𝒜.chart b).symm x ∉ tsupport χ := fun h => hxK ⟨_, h, (𝒜.chart b).right_inv hx⟩
      simp [image_eq_zero_of_notMem_tsupport hn]
    · have hpn : p ∉ tsupport χ := fun hpt => hp ⟨𝒜.chart b p, ⟨p, hpt, rfl⟩, (𝒜.chart b).left_inv (hsupp hpt)⟩
      rw [hAtl.globalize_eq_apply_chart hF.1 (𝒜.chartIndex p) p (hAtl.mem_chart_chartIndex_source p)]
      simp only [F]
      rw [fieldStrength_congr_of_eventuallyEq (A' := A0 (𝒜.chartIndex p)) ((hv0 _ p (hAtl.mem_chart_chartIndex_source p) hpn).mono fun y hy => by simp [hy]), sub_self]
  unfold CompatibleMetric.topologicalCharge
  rw [sub_eq_zero.mp (hsub.symm.trans hint)]

end TopologicalChargeLocalVariation

open TopologicalChargeLocalVariation in
theorem topologicalChargeIndepConnection [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact TopologicalChargeDensityTransgression]
    [Fact LocalDivergenceTheorem] : TopologicalChargeIndepConnection := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M A A' hP hA hA' f
  have hAtl : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hMeas : M.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hMet : M.HasSmoothGaugeOperations (fun _ => 0) := (Fact.out (p := HasSmoothOperations)) M _ hP
  have hCoc : TransitionCocycle.SmoothSectionCalculus M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry) := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry _ _
  have hCW : TopologicalChargeDensityTransgression := Fact.out (p := TopologicalChargeDensityTransgression)
  have hDiv : LocalDivergenceTheorem := Fact.out (p := LocalDivergenceTheorem)
  obtain ⟨χ, hχ⟩ := hAtl.exists_isPartitionOfUnity
  let u : Fin 𝒜.numCharts → GaugePotential r s := fun a x => A' a x - A a x
  have hu : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection u := hMet.isSmoothSection_sub_of_isConnection hA hA'
  let As : Finset (Fin 𝒜.numCharts) → Fin 𝒜.numCharts → GaugePotential r s := fun S a x =>
    A a x + ∑ c ∈ S, χ c ((𝒜.chart a).symm x) • u a x
  have key : ∀ S, M.IsConnection (As S) ∧ M.topologicalCharge f (As S) = M.topologicalCharge f A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h : As ∅ = A := by funext a x; simp [As]
      rw [h]; exact ⟨hA, rfl⟩
    | insert c S hc ih =>
      have hv : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection fun a x => χ c ((𝒜.chart a).symm x) • u a x :=
        hCoc.isSmoothSection_smul (hAtl.isCompatible_localize (χ c)) (hAtl.isSmooth_localize (hχ.contMDiff c)) hu
      have heq : As (insert c S) = fun a y => As S a y + χ c ((𝒜.chart a).symm y) • u a y := by
        funext a y; simp only [As, Finset.sum_insert hc]; abel
      have hpot : M.IsConnection fun a y => As S a y + χ c ((𝒜.chart a).symm y) • u a y :=
        hMet.isConnection_add_of_isSmoothSection ih.1 hv
      rw [heq]
      exact ⟨hpot, (topologicalCharge_add_cutoff_smul_eq M hAtl hMeas hMet hCW hDiv ih.1 (hχ.contMDiff c) c (hχ.tsupport_subset c)
        (fun a => hu.1 a) hpot f).trans ih.2⟩
  have hfin : As Finset.univ = A' := by
    funext a x
    simp only [As, ← Finset.sum_smul, hχ.sum_eq_one, one_smul, u]
    abel
  rw [← hfin]; exact (key _).2.symm

instance instFactTopologicalChargeIndepConnection
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact TopologicalChargeDensityTransgression]
    [Fact LocalDivergenceTheorem] : Fact TopologicalChargeIndepConnection := ⟨topologicalChargeIndepConnection⟩

end MonopoleEquations
