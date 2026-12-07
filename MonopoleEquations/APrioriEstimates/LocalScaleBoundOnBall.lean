import MonopoleEquations.APrioriEstimates.LocalScaleQuantityTransition
import MonopoleEquations.APrioriEstimates.PinnedPerturbationSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.ChartIndependentLocalBounds

theorem exists_localScaleQuantity_le_on_ball {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ℝ → ConformalStructureData B} {Ω : Set X}
    (hp : IsSmoothStructureFamily S) (hok : ∀ s, (S s).Admissible Ω) (b : Fin 𝒜.numCharts) (x₀ : RealFourSpace) (hx₀ : x₀ ∈ 𝒜.chartTarget b) :
    ∃ r > 0, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x₀ r, localScaleQuantity (S s) b y ≤ M := by
  have hU : IsOpen (𝒜.chartTarget b) := (𝒜.chart b).open_target
  have he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (fun s => (S s).metric.frame b) z.1 z.2) (univ ×ˢ 𝒜.chartTarget b) := hp.1 b
  have hinv : ∀ s, ∀ x ∈ 𝒜.chartTarget b, ((S s).metric.frame b x).IsInvertible := fun s x hx => ((S s).metric.frame_isSmoothOn b).isInvertible x hx
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (fun s => 𝒜.localize (S s).conformalFactor b) z.1 z.2) (univ ×ˢ 𝒜.chartTarget b) :=
    PinnedPerturbation.contDiffOn_localize_of_contMDiff (F := fun s p => (S s).conformalFactor p) hp.2.1 b
  have hth0 := PinnedPerturbation.contDiffOn_scaledComplexGradient (e := fun s => (S s).metric.frame b) hU he (1 / 4) (f := fun s => 𝒜.localize (S s).conformalFactor b) hf
  have hth : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => quarterComplexGradient ((S z.1).metric.frame b) (𝒜.localize (S z.1).conformalFactor b) z.2)
      (univ ×ˢ 𝒜.chartTarget b) := hth0.congr fun z _ => by simp only [quarterComplexGradient]
  have hka := PinnedPerturbation.contDiffOn_connectionFormJKPart (e := fun s => (S s).metric.frame b) hU he hinv
  have hph := PinnedPerturbation.contDiffOn_quarterTwistSelfDualCurvature (e := fun s => (S s).metric.frame b) hU he hinv (f := fun s => 𝒜.localize (S s).conformalFactor b) hf
  have hcont : ContinuousOn (fun z : ℝ × RealFourSpace => localScaleQuantity (S z.1) b z.2) (univ ×ˢ 𝒜.chartTarget b) := by
    unfold localScaleQuantity
    exact ((continuousOn_const.add (hth.continuousOn.norm.pow 2)).add (hka.continuousOn.norm.pow 2)).add
      hph.continuousOn.norm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall x₀ (ε / 2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedBall x₀ (ε / 2) ⊆ univ ×ˢ 𝒜.chartTarget b := fun z hz =>
    ⟨trivial, hball (lt_of_le_of_lt (mem_closedBall.1 hz.2) (by linarith))⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨ε / 2, by linarith, C, fun s hs y hy => ?_⟩
  exact (le_abs_self _).trans (hC (s, y) ⟨hs, ball_subset_closedBall hy⟩)

end MonopoleEquations.ChartIndependentLocalBounds
