import MonopoleEquations.BubblingCompactness.BubbleLimitStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OffFiniteEquivalenceConvergence

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {l : Ultrafilter ι}

theorem uniformContDiffBound_const (tn : ι → ℝ) (t' : ℝ) (ht : Tendsto tn (l : Filter ι) (𝓝 t')) (x : RealFourSpace) (ρ : ℝ)
    (k : ℕ) : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k (fun n (_ : RealFourSpace) => tn n) := by
  refine ⟨|t'| + 1, ?_⟩
  have h1 : ∀ᶠ n in (l : Filter ι), tn n ∈ ball t' 1 := ht (ball_mem_nhds _ one_pos)
  filter_upwards [h1] with n hn
  refine ⟨isOpen_ball, contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
    rw [mem_ball, Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (tn n) t'
    rw [Real.norm_eq_abs]; linarith
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]; positivity

theorem tendstoSmoothLocally_comp_tendsto [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {U : Set RealFourSpace} (hU : IsOpen U) (F : ℝ × RealFourSpace → W)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (tn : ι → ℝ) (t' : ℝ) (ht : Tendsto tn (l : Filter ι) (𝓝 t')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => F (tn n, y)) (fun y => F (t', y)) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU ?_ ?_
  · intro x hx k
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ε / 2, by positivity, ?_⟩
    have hK : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
    have hid : UniformContDiffBound (l : Filter ι) (fun _ => ball x (ε / 2)) k (fun _ (y : RealFourSpace) => y) :=
      ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace RealFourSpace l (fun _ => ball x (ε / 2)) k (fun _ y => y)).2.2 univ
        (closedBall x (ε / 2)) (fun y => y) isOpen_univ (isCompact_closedBall _ _) (subset_univ _)
        contDiffOn_id (.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
    have hp : UniformContDiffBound (l : Filter ι) (fun _ => ball x (ε / 2)) k (fun n (y : RealFourSpace) => (tn n, y)) :=
      (uniformContDiffBound_const tn t' ht x _ k).prodMk hid
    have h1 : ∀ᶠ n in (l : Filter ι), tn n ∈ closedBall t' 1 :=
      ht (closedBall_mem_nhds _ one_pos)
    exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (ℝ × RealFourSpace) W l (fun _ => ball x (ε / 2)) k
      (fun n y => (tn n, y))).2.1 (univ ×ˢ U) (closedBall t' 1 ×ˢ closedBall x (ε / 2)) F hO
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (prod_mono (subset_univ _) hK) hF hp
      (h1.mono fun n hn y hy => ⟨hn, ball_subset_closedBall hy⟩)
  · intro x hx
    have hc : ContinuousAt F (t', x) :=
      hF.continuousOn.continuousAt (hO.mem_nhds ⟨trivial, hx⟩)
    exact hc.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)

end

theorem integral_eq_of_frame_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    {𝒜 : FiniteAtlas X} (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, h]

theorem frameGeometry_frame {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl

theorem frameGeometry_integral_eq_of_frame_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {r s : ℕ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (M' : CompatibleMetric B') (h : M.frame = M'.frame) (f : 𝒜.LocalFamily ℝ) :
    M.frameGeometry.integral f = M'.frameGeometry.integral f :=
  integral_eq_of_frame_eq _ _ ((frameGeometry_frame M).trans (h.trans (frameGeometry_frame M').symm)) f

theorem metric_frame {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) : (B'.metric M t).frame = (M t).frame := rfl

theorem metric_frameGeometry_integral {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) :
    (B'.metric M t).frameGeometry.integral = (M t).frameGeometry.integral := funext fun f => frameGeometry_integral_eq_of_frame_eq _ _ (metric_frame B' M t) f

end OffFiniteEquivalenceConvergence
end MonopoleEquations
