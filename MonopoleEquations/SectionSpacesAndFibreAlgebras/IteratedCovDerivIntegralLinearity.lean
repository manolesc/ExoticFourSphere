import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace IteratedCovDerivInnerProduct

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {Γ : Connection W}

theorem iteratedCovariantDerivTensor_add (hU : IsOpen U) {u v : RealFourSpace → W} (hu : ∀ j, ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor e Γ j u) U)
    (hv : ∀ j, ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor e Γ j v) U) {x : RealFourSpace} (hx : x ∈ U) (k : ℕ) :
    iteratedCovariantDerivTensor e Γ k (fun y => u y + v y) x = iteratedCovariantDerivTensor e Γ k u x + iteratedCovariantDerivTensor e Γ k v x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hev : iteratedCovariantDerivTensor e Γ k (fun y => u y + v y) =ᶠ[𝓝 x]
        fun y => iteratedCovariantDerivTensor e Γ k u y + iteratedCovariantDerivTensor e Γ k v y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih hy
    have hdu : DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ k u) x :=
      ((hu k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hdv : DifferentiableAt ℝ (iteratedCovariantDerivTensor e Γ k v) x :=
      ((hv k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    refine PiLp.ext fun I => ?_
    rw [iteratedCovariantDeriv_succ_apply, (covariantDerivAlong_congr hev (I 0)).eq_of_nhds, covariantDerivAlong_add hdu hdv]
    rfl
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chart_apply_mem_chartTarget_chartIndex (p : X) : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
  (𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec

theorem globalize_congr {α : Type} {f g : 𝒜.LocalFamily α} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    𝒜.globalize f = 𝒜.globalize g := by
  funext p
  exact h _ _ (chart_apply_mem_chartTarget_chartIndex p)

variable [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜)

theorem integral_congr {f g : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) : G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral; rw [globalize_congr h]

theorem integral_family_add {f g : 𝒜.LocalFamily ℝ} (hf : Integrable (𝒜.globalize f) G.frameVolumeMeasure) (hg : Integrable (𝒜.globalize g) G.frameVolumeMeasure) :
    G.integral (fun a x => f a x + g a x) = G.integral f + G.integral g := by
  unfold OrthonormalFrameMetric.integral
  exact integral_add hf hg

theorem integral_family_const_mul (c : ℝ) (f : 𝒜.LocalFamily ℝ) : G.integral (fun a x => c * f a x) = c * G.integral f := by
  unfold OrthonormalFrameMetric.integral
  exact integral_const_mul c _
end

end IteratedCovDerivInnerProduct
end MonopoleEquations
