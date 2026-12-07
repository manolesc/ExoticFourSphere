import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreBallSupremum
open PlanarFieldEquations DeckPeriodicTubeSolutions

def supClosedBallTen {W : Type} [NormedAddCommGroup W] (f : W → ℝ) : ℝ := sSup (f '' closedBall (0 : W) 10)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem bddAbove_image_closedBall_ten (f : W → ℝ) (hf : Continuous f) : BddAbove (f '' closedBall (0 : W) 10) :=
  ((isCompact_closedBall (0 : W) 10).image hf).bddAbove

theorem nonempty_closedBall_ten : (closedBall (0 : W) 10).Nonempty := ⟨0, by simp⟩

theorem supClosedBallTen_nonneg (f : W → ℝ) (hf : Continuous f) (hnn : ∀ v, 0 ≤ f v) : 0 ≤ supClosedBallTen f :=
  (hnn 0).trans (le_csSup (bddAbove_image_closedBall_ten f hf) ⟨0, by simp, rfl⟩)

theorem le_supClosedBallTen (f : W → ℝ) (hf : Continuous f) (hnn : ∀ v, 0 ≤ f v) (h0 : ∀ v, 10 ≤ ‖v‖ → f v = 0)
    (v : W) : f v ≤ supClosedBallTen f := by
  by_cases hv : ‖v‖ ≤ 10
  · exact le_csSup (bddAbove_image_closedBall_ten f hf) ⟨v, by simpa using hv, rfl⟩
  · rw [h0 v (le_of_lt (not_le.1 hv))]
    exact supClosedBallTen_nonneg f hf hnn

theorem supClosedBallTen_le (f : W → ℝ) (c : ℝ) (h : ∀ v, ‖v‖ ≤ 10 → f v ≤ c) : supClosedBallTen f ≤ c :=
  csSup_le (nonempty_closedBall_ten.image f) (by rintro _ ⟨v, hv, rfl⟩; exact h v (by simpa using hv))

theorem supClosedBallTen_eq_zero_of_forall_eq_zero (f : W → ℝ) (h : ∀ v, f v = 0) : supClosedBallTen f = 0 := by
  have : f = fun _ => 0 := funext h
  subst this
  unfold supClosedBallTen
  rw [nonempty_closedBall_ten.image_const, csSup_singleton]

theorem continuousOn_supClosedBallTen {γ : Type} [TopologicalSpace γ] (f : γ → W → ℝ) (S : Set γ)
    (hf : ContinuousOn (fun p : γ × W => f p.1 p.2) (S ×ˢ univ)) : ContinuousOn (fun y => supClosedBallTen (f y)) S := by
  have hc : Continuous fun p : S × W => f p.1.1 p.2 :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, trivial⟩)
  have := (isCompact_closedBall (0 : W) 10).continuous_sSup (f := fun (y : S) v => f y.1 v) hc
  exact continuousOn_iff_continuous_restrict.2 this
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem transition_mem_overlap_and_transition_transition_eq {a b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.overlap a b) :
    𝒜.transition a b y ∈ 𝒜.overlap b a ∧ 𝒜.transition b a (𝒜.transition a b y) = y := by
  obtain ⟨h1, h2⟩ := hy
  have hs : (𝒜.chart a).symm y ∈ (𝒜.chart a).source := (𝒜.chart a).map_target h1
  have e1 : (𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm y)) = (𝒜.chart a).symm y := (𝒜.chart b).left_inv h2
  refine ⟨⟨(𝒜.chart b).map_source h2, ?_⟩, ?_⟩
  · show (𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm y)) ∈ (𝒜.chart a).source
    rw [e1]; exact hs
  · show 𝒜.chart a ((𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm y))) = y
    rw [e1, (𝒜.chart a).right_inv h1]

theorem mem_chart_chartIndex_source (p : X) : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec

variable {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def fibreBallSup (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (a : Fin 𝒜.numCharts) (y : RealFourSpace) : ℝ := supClosedBallTen fun v => ‖Xp a y v‖
def globalFibreBallSup (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (p : X) : ℝ := fibreBallSup Xp (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)

variable {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)}

theorem continuousOn_uncurry_of_isEquivariantPointwisePerturbation (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp) (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun p : RealFourSpace × RepresentationSpace => Xp a p.1 p.2) (𝒜.chartTarget a ×ˢ univ) :=
  (hXp.isSmoothFibreMapFamily.contDiffOn a).continuousOn.comp
    (by fun_prop : Continuous fun p : RealFourSpace × RepresentationSpace => ((0 : ℝ), p.1, p.2)).continuousOn
    (fun p hp => ⟨trivial, hp.1, trivial⟩)

theorem continuous_norm_of_isEquivariantPointwisePerturbation (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) :
    Continuous fun v => ‖Xp a y v‖ :=
  ((continuousOn_uncurry_of_isEquivariantPointwisePerturbation hXp a).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩)).norm

theorem norm_le_fibreBallSup (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp) (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0)
    {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) (v : RepresentationSpace) : ‖Xp a y v‖ ≤ fibreBallSup Xp a y :=
  le_supClosedBallTen _ (continuous_norm_of_isEquivariantPointwisePerturbation hXp hy) (fun _ => norm_nonneg _) (fun v hv => by rw [hz a y hy v hv, norm_zero]) v

theorem fibreBallSup_nonneg (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) : 0 ≤ fibreBallSup Xp a y :=
  supClosedBallTen_nonneg _ (continuous_norm_of_isEquivariantPointwisePerturbation hXp hy) (fun _ => norm_nonneg _)

theorem fibreBallSup_transition_le (hY : B.equationCocycle.IsOrthogonalCocycle) (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0) {a b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.overlap a b) :
    fibreBallSup Xp b (𝒜.transition a b y) ≤ fibreBallSup Xp a y := by
  refine supClosedBallTen_le _ _ fun v _ => ?_
  have hc : Xp a y (B.positiveActionCocycle a b y v) = B.equationCocycle a b y (Xp b (𝒜.transition a b y) v) := hXp.isSmoothFibreMapFamily.apply_transition_eq 0 a b y hy v
  rw [← hY.norm_apply_eq a b y hy, ← hc]
  exact norm_le_fibreBallSup hXp hz hy.1 _

theorem fibreBallSup_transition_eq (hY : B.equationCocycle.IsOrthogonalCocycle) (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0) {a b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.overlap a b) :
    fibreBallSup Xp b (𝒜.transition a b y) = fibreBallSup Xp a y := by
  refine le_antisymm (fibreBallSup_transition_le hY hXp hz hy) ?_
  have h := fibreBallSup_transition_le hY hXp hz (transition_mem_overlap_and_transition_transition_eq hy).1
  rwa [(transition_mem_overlap_and_transition_transition_eq hy).2] at h

theorem globalFibreBallSup_eq_fibreBallSup_chart (hY : B.equationCocycle.IsOrthogonalCocycle) (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0) {a : Fin 𝒜.numCharts} {p : X} (hp : p ∈ (𝒜.chart a).source) :
    globalFibreBallSup Xp p = fibreBallSup Xp a (𝒜.chart a p) := by
  have hy : 𝒜.chart a p ∈ 𝒜.overlap a (𝒜.chartIndex p) :=
    ⟨(𝒜.chart a).map_source hp, by show (𝒜.chart a).symm (𝒜.chart a p) ∈ (𝒜.chart (𝒜.chartIndex p)).source; rw [(𝒜.chart a).left_inv hp]; exact mem_chart_chartIndex_source p⟩
  have h := fibreBallSup_transition_eq hY hXp hz hy
  have e : 𝒜.transition a (𝒜.chartIndex p) (𝒜.chart a p) = 𝒜.chart (𝒜.chartIndex p) p := by
    show 𝒜.chart (𝒜.chartIndex p) ((𝒜.chart a).symm (𝒜.chart a p)) = _; rw [(𝒜.chart a).left_inv hp]
  rw [e] at h
  exact h

theorem norm_le_globalFibreBallSup_chart_symm (hY : B.equationCocycle.IsOrthogonalCocycle) (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0) (a : Fin 𝒜.numCharts) (y : RealFourSpace) (hy : y ∈ 𝒜.chartTarget a) (v : RepresentationSpace) :
    ‖Xp a y v‖ ≤ globalFibreBallSup Xp ((𝒜.chart a).symm y) := by
  rw [globalFibreBallSup_eq_fibreBallSup_chart hY hXp hz ((𝒜.chart a).map_target hy), (𝒜.chart a).right_inv hy]
  exact norm_le_fibreBallSup hXp hz hy v

theorem globalFibreBallSup_nonneg (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp) (p : X) : 0 ≤ globalFibreBallSup Xp p :=
  fibreBallSup_nonneg hXp ((𝒜.chart _).map_source (mem_chart_chartIndex_source p))

theorem continuous_globalFibreBallSup (hY : B.equationCocycle.IsOrthogonalCocycle) (hXp : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0) : Continuous (globalFibreBallSup Xp) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set a := 𝒜.chartIndex p₀
  have hFc : ContinuousOn (fibreBallSup Xp a) (𝒜.chartTarget a) :=
    continuousOn_supClosedBallTen (fun y v => ‖Xp a y v‖) _ (continuousOn_uncurry_of_isEquivariantPointwisePerturbation hXp a).norm
  have h1 : ContinuousAt (fibreBallSup Xp a ∘ 𝒜.chart a) p₀ :=
    (hFc.continuousAt ((𝒜.chart a).open_target.mem_nhds ((𝒜.chart a).map_source (mem_chart_chartIndex_source p₀)))).comp
      ((𝒜.chart a).continuousAt (mem_chart_chartIndex_source p₀))
  refine h1.congr ?_
  filter_upwards [(𝒜.chart a).open_source.mem_nhds (mem_chart_chartIndex_source p₀)] with p hp
  exact (globalFibreBallSup_eq_fibreBallSup_chart hY hXp hz hp).symm

theorem globalFibreBallSup_eq_zero_of_forall_eq_zero {p : X} (h : ∀ v, Xp (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) v = 0) :
    globalFibreBallSup Xp p = 0 :=
  supClosedBallTen_eq_zero_of_forall_eq_zero _ fun v => by rw [h v, norm_zero]

end
end FibreBallSupremum
end MonopoleEquations
