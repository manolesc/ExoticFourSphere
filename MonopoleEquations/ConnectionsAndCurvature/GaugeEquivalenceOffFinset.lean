import MonopoleEquations.ConnectionsAndCurvature.SeparatedChartBalls
import MonopoleEquations.BubbleTreeModels.DeformationComplex
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B B' : LiftedPrincipalBundle P 𝒜}

theorem fieldStrength_congr_of_eventuallyEq {e : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A') :
    fieldStrength e A x = fieldStrength e A' x := by
  have hx : A x = A' x := h.self_of_nhds
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e.directionalDeriv i (fun y => A' y j) x := fun i j =>
    Frame.directionalDeriv_congr (h.mono fun y hy => by simp [hy]) i
  simp only [fieldStrength, hd, hx]

structure IsGaugeEquivOffFinset (B B' : LiftedPrincipalBundle P 𝒜) (S : Finset X) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop where
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTargetOver (↑S)ᶜ a)
  mem_unitary : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, g a x ∈ unitary (GaugeAmbientAlgebra r s)
  mul_gaugePart_eq_gaugePart_mul : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a,
    g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * g b (𝒜.transition a b x)

def gaugeTransformedPotential (M : CompatibleMetric B) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (A : Fin 𝒜.numCharts → GaugePotential r s) : Fin 𝒜.numCharts → GaugePotential r s :=
  fun a => gaugeTransform (M.frame a) (g a) (A a)

def weightedPotentialDiff (β : 𝒜.LocalFamily ℝ) (A0 A1 : Fin 𝒜.numCharts → GaugePotential r s) : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  fun b x => β b x • (A0 b x - A1 b x)

variable {S : Finset X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem isOpen_compl_finset : IsOpen ((↑S : Set X)ᶜ) := S.finite_toSet.isClosed.isOpen_compl

theorem frame_isSmoothOn_chartTargetOver (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B) (b : Fin 𝒜.numCharts) :
    (M.frame b).IsSmoothOn (𝒜.chartTargetOver (↑S)ᶜ b) :=
  (M.frame_isSmoothOn b).mono (h𝒜.isOpen_chartImage _ isOpen_compl_finset b) Set.inter_subset_left

theorem gaugeTransformedPotential_contDiffOn [Fact ConnectionTransitionCovariance] (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hg : IsGaugeEquivOffFinset B B' S g)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (b : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (gaugeTransformedPotential M g A b) (𝒜.chartTargetOver (↑S)ᶜ b) :=
  contDiffOn_gaugeTransform (frame_isSmoothOn_chartTargetOver h𝒜 M b) (hg.contDiffOn b) (hg.mem_unitary b) ((hA.smooth b).mono Set.inter_subset_left)

theorem gaugeTransformedPotential_eq_transitionPotential [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hS : HasSameSpinTransitions B B')
    (hg : IsGaugeEquivOffFinset B B' S g) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (b c : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.overlap b c ∩ 𝒜.chartTargetOver (↑S)ᶜ b,
      gaugeTransformedPotential M g A b x = transitionPotential (M.frame b) (𝒜.transition b c) (B'.liftedTransition b c) (gaugeTransformedPotential M g A c) x := by
  intro x hx
  have hU1 : IsOpen (𝒜.overlap b c ∩ 𝒜.chartTargetOver (↑S)ᶜ b) :=
    (h𝒜.isOpen_overlap b c).inter (h𝒜.isOpen_chartImage _ isOpen_compl_finset b)
  have TC := (Fact.out (p := TransitionGroupoidLaws))
  obtain ⟨Tb, hTb⟩ := (Fact.out (p := ConnectionTransitionCovariance)).gaugeTransform_isTransition (frame_isSmoothOn_chartTargetOver h𝒜 M b) (hg.contDiffOn b) (hg.mem_unitary b)
  obtain ⟨Tc, hTc⟩ := (Fact.out (p := ConnectionTransitionCovariance)).gaugeTransform_isTransition (frame_isSmoothOn_chartTargetOver h𝒜 M c) (hg.contDiffOn c) (hg.mem_unitary c)
  have heov : (M.frame b).IsSmoothOn (𝒜.overlap b c) :=
    (M.frame_isSmoothOn b).mono (h𝒜.isOpen_overlap b c) (h𝒜.overlap_subset b c)
  have Tb1 := FrameTransition.of_mapsTo_target (TC.isTransition_of_subset Tb hU1 Set.inter_subset_right) heov (fun y hy => hy.1)
  have c1 := (TC.isTransition_comp_and_potential_comp Tb1 (M.isTransition b c)).2 (A c) x hx
  have Tbc := FrameTransition.of_mapsTo_target (TC.isTransition_of_subset ((M.ofSameSpinTransitions hS).isTransition b c) hU1 Set.inter_subset_left)
    (frame_isSmoothOn_chartTargetOver h𝒜 M c) (fun y hy => ⟨((M.ofSameSpinTransitions hS).isTransition b c).isLocalIsometry.mapsTo hy.1, by
      show (𝒜.chart c).symm (𝒜.transition b c y) ∈ ((↑S : Set X)ᶜ)
      rw [chart_symm_transition hy.1]; exact hy.2.2⟩)
  have c2 := (TC.isTransition_comp_and_potential_comp Tbc Tc).2 (A c) x hx
  simp only [gaugeTransformedPotential]
  rw [gaugeTransform_congr_apply (M.frame b) (g b) (hA.eq_transitionPotential b c x hx.1), ← hTb, c1, ← hTc]
  erw [c2]
  apply transitionPotential_congr_eventuallyEq
  filter_upwards [hU1.mem_nhds hx] with y hy
  obtain ⟨h1, h2⟩ := hS b c y hy.1
  have h3 := hg.mul_gaugePart_eq_gaugePart_mul b c y hy
  simp only [SpinGaugeMonoid.gaugePart] at h3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [h1]
  · simp [h2]
  · simpa using h3

end PotentialExtensionOffFinset
end MonopoleEquations
