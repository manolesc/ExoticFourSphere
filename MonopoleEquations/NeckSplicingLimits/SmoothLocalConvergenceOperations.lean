import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.NeckSplicingLimits.UniformContDiffBound
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceOperations
variable {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set E}
variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_congr (f g : ι → E → W) (f' g' : E → W) (hf : TendstoSmoothLocally (l : Filter ι) U f f') (he : EqOn g' f' U)
    (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => ?_)
  · obtain ⟨ρ₀, h₀, u₀⟩ := locallyUniformContDiffBounded hf x hx k
    obtain ⟨ρ₁, h₁, e₁⟩ := hl x hx
    refine ⟨min ρ₀ ρ₁, lt_min h₀ h₁, ((Fact.out : UniformContDiffBoundClosure) ι E W W W (l : Filter ι) _).1 k f g
      (uniformContDiffBound_ball_mono u₀ (min_le_left _ _)) (e₁.mono fun n hn => hn.mono (ball_subset_ball (min_le_right _ _)))⟩
  · obtain ⟨ρ₁, h₁, e₁⟩ := hl x hx
    rw [he hx]
    exact (tendsto_apply hf x hx).congr' (e₁.mono fun n hn => (hn (mem_ball_self h₁)).symm)

theorem tendstoSmoothLocally_const (f' : E → W) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f' U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => f') f' := by
  refine of_locallyUniformContDiffBounded_of_tendsto hU (fun x hx k => ?_) (fun _ _ => tendsto_const_nhds)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨ε / 2, by positivity, ((Fact.out : UniformContDiffBoundComp) ι E W W (l : Filter ι) (fun _ => ball x (ε / 2)) k
    (fun _ => f')).2.2 U (closedBall x (ε / 2)) f' hU (isCompact_closedBall _ _)
    ((closedBall_subset_ball (by linarith)).trans hεU) hf
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)⟩

theorem tendstoSmoothLocally_fun_const_of_tendsto (c : ι → W) (c' : W) (hU : IsOpen U) (h : Tendsto c (l : Filter ι) (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) fun _ => c' :=
  of_locallyUniformContDiffBounded_of_tendsto hU (locallyUniformContDiffBounded_const_of_tendsto hU h) (fun _ _ => h)

theorem tendstoSmoothLocally_prodMk (f : ι → E → W) (f' : E → W) (g : ι → E → W') (g' : E → W')
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (f n x, g n x)) (fun x => (f' x, g' x)) := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => (tendsto_apply hf x hx).prodMk_nhds (tendsto_apply hg x hx))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_ball_uniformContDiffBound_of_locallyBounded (locallyUniformContDiffBounded hf) (locallyUniformContDiffBounded hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι E W W' W' (l : Filter ι) _).2.2.2.2.2.1 k f g u u'⟩

theorem tendstoSmoothLocally_bilinear (f : ι → E → W) (f' : E → W) (g : ι → E → W') (g' : E → W')
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') (β : W →L[ℝ] W' →L[ℝ] W'') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => β (f n x) (g n x)) fun x => β (f' x) (g' x) := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx =>
    (β.continuous₂.tendsto (f' x, g' x)).comp ((tendsto_apply hf x hx).prodMk_nhds (tendsto_apply hg x hx)))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_ball_uniformContDiffBound_of_locallyBounded (locallyUniformContDiffBounded hf) (locallyUniformContDiffBounded hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι E W W' W'' (l : Filter ι) _).2.2.2.2.1 k β f g u u'⟩

theorem tendstoSmoothLocally_add (f g : ι → E → W) (f' g' : E → W) (hf : TendstoSmoothLocally (l : Filter ι) U f f')
    (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + g n x) fun x => f' x + g' x := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => (tendsto_apply hf x hx).add (tendsto_apply hg x hx))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_ball_uniformContDiffBound_of_locallyBounded (locallyUniformContDiffBounded hf) (locallyUniformContDiffBounded hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι E W W W (l : Filter ι) _).2.2.1 k f g u u'⟩

theorem tendsto_apply_of_tendstoSmoothLocally (f : ι → E → W) (f' : E → W) (y : ι → E) (y' : E) (hf : TendstoSmoothLocally (l : Filter ι) U f f')
    (hy : y' ∈ U) (ht : Tendsto y (l : Filter ι) (𝓝 y')) :
    Tendsto (fun n => f n (y n)) (l : Filter ι) (𝓝 (f' y')) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hf.isOpen y' hy
  have hK : closedBall y' (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  refine (tendstoUniformlyOn_of_isCompact hf _ hK (isCompact_closedBall _ _)).tendsto_comp
    (hf.contDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds hy)).continuousWithinAt ?_
  refine tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩
  exact (ht.eventually (closedBall_mem_nhds y' (by positivity)))

theorem tendstoSmoothLocally_of_locally (f : ι → E → W) (f' : E → W) (h : ∀ x ∈ U, ∃ O, x ∈ O ∧ TendstoSmoothLocally (l : Filter ι) O f f')
    (hU : IsOpen U) : TendstoSmoothLocally (l : Filter ι) U f f' := by
  refine of_locallyUniformContDiffBounded_of_tendsto hU (fun x hx k => ?_) (fun x hx => ?_)
  · obtain ⟨O, hxO, hO⟩ := h x hx
    exact locallyUniformContDiffBounded hO x hxO k
  · obtain ⟨O, hxO, hO⟩ := h x hx
    exact tendsto_apply hO x hxO

end SmoothLocalConvergenceOperations
end MonopoleEquations
