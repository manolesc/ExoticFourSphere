import MonopoleEquations.BubbleTreeModels.QuaternionMultiplicationMaps
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def flatBubble : TwoChartConnection r s := ⟨fun _ => 1, 0, 0⟩

theorem fieldStrength_zero (e : Frame) (x : RealFourSpace) : fieldStrength e (0 : GaugePotential r s) x = 0 := by
  ext i j; simp [fieldStrength, Frame.directionalDeriv]

theorem flatBubble_isSmoothAntiSelfDual : (flatBubble : TwoChartConnection r s).IsSmoothAntiSelfDual where
  isClutchingMap := ⟨contDiffOn_const, fun _ _ => one_mem _⟩
  contDiff_potential := contDiff_const
  contDiff_potentialAtInfinity := contDiff_const
  potential_eq_gaugeTransform_pullback_of_ne_zero := fun y _ => by
    ext i
    simp [flatBubble, gaugeTransform, pullbackPotential, Frame.directionalDeriv]
  selfDualFieldStrength_eq_zero := fun y => by simp [flatBubble, selfDualFieldStrength, fieldStrength_zero]

theorem energyDensity_flatBubble (y : RealFourSpace) : (flatBubble : TwoChartConnection r s).energyDensity y = 0 := by
  simp [TwoChartConnection.energyDensity, flatBubble, antiSelfDualEnergyDensity, antiSelfDualFieldStrength, fieldStrength_zero]

theorem energy_flatBubble : (flatBubble : TwoChartConnection r s).energy = 0 := by
  simp [TwoChartConnection.energy, energyDensity_flatBubble]

theorem firstOrderOperator_zero {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) : covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]

theorem coupledFirstOrderOperator_zero (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e A (fun _ => (0 : V)) x = 0 := by
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, firstOrderOperator_zero]

theorem zero_mem_chiralAdjointL2Kernel (P : QuaternionicRepresentation r s V) (v : TwoChartConnection r s) : (0 : RealFourSpace → V) ∈ v.chiralAdjointL2Kernel P :=
  ⟨contDiff_const, fun y => coupledFirstOrderOperator_zero P _ _ y, by simp⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem zero_mem_chiralAdjointSolutionSet (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) :
    (0 : ThickenedTargetSpace 𝒜 V p.numWords) ∈ p.chiralAdjointSolutionSet M c := by
  refine ⟨Submodule.zero_mem _, fun a x _ => ?_⟩
  have h1 : (0 : ThickenedTargetSpace 𝒜 V p.numWords).1 a = fun _ => 0 := rfl
  rw [h1, coupledFirstOrderOperator_zero]
  simp [ThickeningChoice.wordCombination]

theorem globalize_congr {α : Type} (f g : 𝒜.LocalFamily α) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    𝒜.globalize f = 𝒜.globalize g := by
  funext q
  exact h _ _ ((𝒜.chart (𝒜.chartIndex q)).map_source (𝒜.exists_mem_chart_source q).choose_spec)

theorem integral_congr [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) (f g : 𝒜.LocalFamily ℝ) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral; rw [globalize_congr f g h]

theorem familyIntegral_zero [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) : G.integral (fun _ _ => 0) = 0 := by
  simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]

theorem spinorParameterInner_zero_right [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ} (ξ : ThickenedTargetSpace 𝒜 V N) :
    ThickeningChoice.spinorParameterInner M ξ 0 = 0 := by
  simp [ThickeningChoice.spinorParameterInner, familyIntegral_zero]

theorem spinorParameterInner_zero_left [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ} (ξ : ThickenedTargetSpace 𝒜 V N) :
    ThickeningChoice.spinorParameterInner M 0 ξ = 0 := by
  simp [ThickeningChoice.spinorParameterInner, familyIntegral_zero]

theorem inner_groupAction_of_mem_unitary (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) :
    ⟪P.groupAction g v, P.groupAction g w⟫ = ⟪v, w⟫ := by
  rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
    hP.groupAction_one]; rfl

theorem groupAction_groupAction_star (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    P.groupAction g (P.groupAction (star g) v) = v := by
  rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.mul_star_self_of_mem hg, hP.groupAction_one]; rfl

def HasBoundedSlopeOn {α β : Type} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (s : Set α) (f : α → β) : Prop :=
  ∃ C, LipschitzOnWith C f s

section
variable {α α' β γ : Type} [PseudoEMetricSpace α] [PseudoEMetricSpace α'] [PseudoEMetricSpace β]
  [PseudoEMetricSpace γ]
theorem HasBoundedSlopeOn.const (s : Set α) (b : β) : HasBoundedSlopeOn s (fun _ => b) := ⟨0, (LipschitzWith.const b).lipschitzOnWith⟩
theorem HasBoundedSlopeOn.comp_of_dist_le_mul_left {s : Set α} {f : α → β} {g : β → γ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hf : HasBoundedSlopeOn s f) : HasBoundedSlopeOn s (fun x => g (f x)) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨K * C, hg.comp_lipschitzOnWith hC⟩
theorem HasBoundedSlopeOn.comp_of_dist_le_mul_right {s : Set α} {t : Set α'} {f : α → β} {π : α' → α} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (hm : MapsTo π t s) (hf : HasBoundedSlopeOn s f) : HasBoundedSlopeOn t (fun x => f (π x)) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C * K, hC.comp hπ.lipschitzOnWith hm⟩
theorem HasBoundedSlopeOn.prodMk {s : Set α} {f : α → β} {g : α → γ} (hf : HasBoundedSlopeOn s f) (hg : HasBoundedSlopeOn s g) :
    HasBoundedSlopeOn s (fun x => (f x, g x)) := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨C', hC'⟩ := hg; exact ⟨max C C', hC.prodMk hC'⟩
theorem HasBoundedSlopeOn.pi {ι : Type} [Fintype ι] {β' : ι → Type} [∀ i, PseudoEMetricSpace (β' i)] {s : Set α}
    {f : ∀ i, α → β' i} (hf : ∀ i, HasBoundedSlopeOn s (f i)) : HasBoundedSlopeOn s (fun x i => f i x) := by
  choose C hC using hf
  refine ⟨∑ i, C i, fun x hx y hy => ?_⟩
  rw [edist_pi_le_iff]
  intro i
  calc edist (f i x) (f i y) ≤ C i * edist x y := hC i hx hy
    _ ≤ (∑ j, C j : ℝ≥0) * edist x y := by
      gcongr
      exact Finset.single_le_sum (f := C) (fun j _ => zero_le) (Finset.mem_univ i)
end

theorem iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul {A A' W : Type} [PseudoMetricSpace A] [PseudoMetricSpace A'] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : Set A} {U : Set RealFourSpace} {f : A → RealFourSpace → W} (hf : IteratedFDerivTwoDistBoundedOnCompacts D U f) {π : A' → A} {K : ℝ≥0}
    (hπ : LipschitzWith K π) {t : Set A'} (hm : MapsTo π t D) : IteratedFDerivTwoDistBoundedOnCompacts t U (fun x => f (π x)) := by
  intro L hL hLc
  obtain ⟨C, hC⟩ := hf L hL hLc
  refine ⟨max C 0 * K, fun ζ hζ ζ' hζ' x hx j hj => ?_⟩
  calc _ ≤ C * dist (π ζ) (π ζ') := hC _ (hm hζ) _ (hm hζ') x hx j hj
    _ ≤ max C 0 * dist (π ζ) (π ζ') := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (K * dist ζ ζ') := by gcongr; exact hπ.dist_le_mul _ _
    _ = _ := by ring

theorem iteratedFDerivTwoDistBoundedOnCompacts_const {A W : Type} [PseudoMetricSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : Set A) (U : Set RealFourSpace) (f : RealFourSpace → W) : IteratedFDerivTwoDistBoundedOnCompacts D U (fun _ => f) :=
  fun _ _ _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp⟩

end BubbleTreeCover
end MonopoleEquations
