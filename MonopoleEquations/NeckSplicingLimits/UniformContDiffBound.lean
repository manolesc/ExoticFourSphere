import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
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

theorem locallyUniformContDiffBounded [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : LocallyUniformContDiffBounded (l : Filter ι) U f :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).1 l h).1

theorem tendsto_apply [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x)) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).1 l h).2.2.1

theorem tendstoUniformlyOn_of_isCompact [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f g (l : Filter ι) K :=
  fun K hK hc => ((((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).1 l h).2.2.2.1 K hK hc).1

theorem of_locallyUniformContDiffBounded_of_tendsto [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {g : E → W} (hU : IsOpen U)
    (hb : LocallyUniformContDiffBounded (l : Filter ι) U f) (ht : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x))) :
    TendstoSmoothLocally (l : Filter ι) U f g :=
  ((Fact.out : TendstoSmoothLocallyProperties) ι E W U f g).2.2 l hU hb ht

theorem uniformContDiffBound_ball_mono [Fact UniformContDiffBoundClosure] {f : ι → E → W} {x : E} {ρ ρ' : ℝ} {k : ℕ}
    (h : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f) (hρ : ρ' ≤ ρ) :
    UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ') k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W (l : Filter ι) (fun _ => ball x ρ)).2.1 k k _ f h le_rfl
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_ball hρ⟩)

theorem uniformContDiffBound_mono_order [Fact UniformContDiffBoundClosure] {f : ι → E → W} {V : Set E} {k k' : ℕ}
    (h : UniformContDiffBound (l : Filter ι) (fun _ => V) k f) (hV : IsOpen V) (hk : k' ≤ k) :
    UniformContDiffBound (l : Filter ι) (fun _ => V) k' f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W (l : Filter ι) (fun _ => V)).2.1 k k' _ f h hk
    (Eventually.of_forall fun _ => ⟨hV, subset_rfl⟩)

theorem exists_ball_uniformContDiffBound_of_locallyBounded [Fact UniformContDiffBoundClosure] {f : ι → E → W} {g : ι → E → W'} (hf : LocallyUniformContDiffBounded (l : Filter ι) U f)
    (hg : LocallyUniformContDiffBounded (l : Filter ι) U g) (x : E) (hx : x ∈ U) (k : ℕ) :
    ∃ ρ > 0, UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f ∧ UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k g := by
  obtain ⟨ρ₁, h₁, u₁⟩ := hf x hx k
  obtain ⟨ρ₂, h₂, u₂⟩ := hg x hx k
  exact ⟨min ρ₁ ρ₂, lt_min h₁ h₂, uniformContDiffBound_ball_mono u₁ (min_le_left _ _), uniformContDiffBound_ball_mono u₂ (min_le_right _ _)⟩

theorem norm_iteratedFDeriv_zero_sub (F G : E → W) (y : E) :
    ‖iteratedFDeriv ℝ 0 F y - iteratedFDeriv ℝ 0 G y‖ = ‖F y - G y‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem uniformContDiffBound_const {c : ι → W} {V : Set E} (hV : IsOpen V) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ᶠ n in (l : Filter ι), ‖c n‖ ≤ C) : UniformContDiffBound (l : Filter ι) (fun _ => V) k (fun n _ => c n) := by
  refine ⟨C, hc.mono fun n hn => ⟨hV, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; exact hn
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj)]; simpa using hC

theorem locallyUniformContDiffBounded_const_of_tendsto {c : ι → W} {c' : W} (_hU : IsOpen U) (h : Tendsto c (l : Filter ι) (𝓝 c')) :
    LocallyUniformContDiffBounded (l : Filter ι) U (fun n _ => c n) := by
  intro x _ k
  refine ⟨1, one_pos, uniformContDiffBound_const isOpen_ball k (‖c'‖ + 1) (by positivity) ?_⟩
  have := (continuous_norm.tendsto c').comp h
  exact this.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun n hn => hn.le

end SmoothLocalConvergenceOperations
end MonopoleEquations
