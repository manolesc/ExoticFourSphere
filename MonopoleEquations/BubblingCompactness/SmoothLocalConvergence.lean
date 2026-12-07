import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeInvariantConvergence
variable {ι W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem locallyUniformContDiffBounded_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : LocallyUniformContDiffBounded (l : Filter ι) U f :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).1

theorem tendsto_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x)) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.1

theorem tendstoSmoothLocally_of_locallyUniformContDiffBounded [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
    (hb : LocallyUniformContDiffBounded (l : Filter ι) U f) (ht : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x))) :
    TendstoSmoothLocally (l : Filter ι) U f g :=
  ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).2.2 l hU hb ht

theorem tendstoSmoothLocally_of_subset [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) {U' : Set RealFourSpace} (hU' : U' ⊆ U) (ho : IsOpen U') :
    TendstoSmoothLocally (l : Filter ι) U' f g :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.2 U' hU' ho

theorem exists_eventually_norm_le_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    {K : Set RealFourSpace} (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ B, ∀ᶠ n in (l : Filter ι), ∀ y ∈ K, ‖f n y‖ ≤ B := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hKU)
  have hu := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.1 K hKU hK).1
  refine ⟨C + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn y hy
  have h1 := hn y hy
  have h2 := hC y hy
  rw [dist_comm, dist_eq_norm] at h1
  have h3 := norm_le_norm_add_norm_sub' (f n y) (g y)
  linarith

theorem uniformContDiffBound_ball_mono [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} {x : RealFourSpace} {ρ ρ' : ℝ} {k : ℕ}
    (h : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f) (hρ : ρ' ≤ ρ) :
    UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ') k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) (fun _ => ball x ρ)).2.1 k k _ f h le_rfl
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_ball hρ⟩)

theorem exists_ball_uniformContDiffBound_of_pair [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'} (hf : LocallyUniformContDiffBounded (l : Filter ι) U f)
    (hg : LocallyUniformContDiffBounded (l : Filter ι) U g) (x : RealFourSpace) (hx : x ∈ U) (k : ℕ) :
    ∃ ρ > 0, UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f ∧ UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k g := by
  obtain ⟨ρ₁, h₁, u₁⟩ := hf x hx k
  obtain ⟨ρ₂, h₂, u₂⟩ := hg x hx k
  exact ⟨min ρ₁ ρ₂, lt_min h₁ h₂, uniformContDiffBound_ball_mono u₁ (min_le_left _ _), uniformContDiffBound_ball_mono u₂ (min_le_right _ _)⟩

theorem exists_ball_uniformContDiffBound_of_finset [Fact UniformContDiffBoundClosure] {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
    (h : ∀ a ∈ S, LocallyUniformContDiffBounded (l : Filter ι) U (f a)) (x : RealFourSpace) (hx : x ∈ U) (k : ℕ) :
    ∃ ρ > 0, ∀ a ∈ S, UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert b S hb ih =>
    obtain ⟨ρ, hρ, hu⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    obtain ⟨ρ', hρ', hu'⟩ := h b (Finset.mem_insert_self _ _) x hx k
    refine ⟨min ρ ρ', lt_min hρ hρ', fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact uniformContDiffBound_ball_mono hu' (min_le_right _ _)
    · exact uniformContDiffBound_ball_mono (hu a ha) (min_le_left _ _)

theorem tendstoSmoothLocally_congr {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hf : ∀ n x, f n x = f' n x) (hg : ∀ x, g x = g' x) : TendstoSmoothLocally (l : Filter ι) U f' g' := by
  have e1 : f = f' := funext fun n => funext (hf n)
  have e2 : g = g' := funext hg
  subst e1 e2; exact h

theorem tendstoSmoothLocally_of_eventuallyEq_locally {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hloc : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (f' n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U f' g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ', hρ', he⟩ := hloc x hx
  refine ⟨min ρ ρ', lt_min hρ hρ', fun ε hε => ?_⟩
  filter_upwards [hc ε hε, he] with n hn hen
  have hsub : ball x (min ρ ρ') ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have hsub' : ball x (min ρ ρ') ⊆ ball x ρ' := ball_subset_ball (min_le_right _ _)
  refine ⟨(hn.1.mono hsub).congr fun y hy => hen (hsub' hy), fun j hj y hy => ?_⟩
  have hev : f' n =ᶠ[𝓝 y] f n :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) (fun z hz => hen (hsub' hz))
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hn.2 j hj y (hsub hy)

theorem tendstoSmoothLocally_const (hU : IsOpen U) {φ : RealFourSpace → W} (hφ : ContDiffOn ℝ ∞ φ U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => φ) φ := by
  refine ⟨hU, hφ, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ρ, hρ, fun ε hε => Eventually.of_forall fun _ =>
    ⟨hφ.mono hb, fun j _ y _ => by rw [sub_self, norm_zero]; exact hε.le⟩⟩

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]

theorem tendstoSmoothLocally_add {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine tendstoSmoothLocally_of_locallyUniformContDiffBounded hf.isOpen (fun x hx k => ?_) (fun x hx => (tendsto_of_tendstoSmoothLocally hf x hx).add (tendsto_of_tendstoSmoothLocally hg x hx))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_ball_uniformContDiffBound_of_pair (locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) (locallyUniformContDiffBounded_of_tendstoSmoothLocally hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) _).2.2.1 k f f' u u'⟩

theorem tendstoSmoothLocally_continuousLinearMap (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => L (f n x)) (fun x => L (g x)) := by
  refine tendstoSmoothLocally_of_locallyUniformContDiffBounded hf.isOpen (fun x hx k => ?_)
    (fun x hx => (L.continuous.tendsto _).comp (tendsto_of_tendstoSmoothLocally hf x hx))
  obtain ⟨ρ, hρ, u⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally hf x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' (l : Filter ι) _).2.2.2.1 k L f u⟩

theorem tendstoSmoothLocally_bilinear (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} {f' : ι → RealFourSpace → W'}
    {g' : RealFourSpace → W'} (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => B (f n x) (f' n x)) (fun x => B (g x) (g' x)) := by
  refine tendstoSmoothLocally_of_locallyUniformContDiffBounded hf.isOpen (fun x hx k => ?_) (fun x hx =>
    (B.continuous₂.tendsto (g x, g' x)).comp ((tendsto_of_tendstoSmoothLocally hf x hx).prodMk_nhds (tendsto_of_tendstoSmoothLocally hg x hx)))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_ball_uniformContDiffBound_of_pair (locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) (locallyUniformContDiffBounded_of_tendstoSmoothLocally hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' (l : Filter ι) _).2.2.2.2.1 k B f f' u u'⟩

theorem tendstoSmoothLocally_sum {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W} {g : κ → RealFourSpace → W} (hU : IsOpen U)
    (h : ∀ a ∈ S, TendstoSmoothLocally (l : Filter ι) U (f a) (g a)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ∑ a ∈ S, f a n x) (fun x => ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendstoSmoothLocally_const hU contDiffOn_const
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    exact tendstoSmoothLocally_add (h b (Finset.mem_insert_self _ _)) (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem tendstoSmoothLocally_piLp {κ : Type} [Fintype κ] {f : ι → RealFourSpace → PiLp 2 (fun _ : κ => W)}
    {g : RealFourSpace → PiLp 2 (fun _ : κ => W)} (hU : IsOpen U)
    (h : ∀ a, TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x a) (fun x => g x a)) :
    TendstoSmoothLocally (l : Filter ι) U f g := by
  refine tendstoSmoothLocally_of_locallyUniformContDiffBounded hU (fun x hx k => ?_) (fun x hx => ?_)
  · obtain ⟨ρ, hρ, hu⟩ := exists_ball_uniformContDiffBound_of_finset Finset.univ (fun a _ => locallyUniformContDiffBounded_of_tendstoSmoothLocally (h a)) x hx k
    exact ⟨ρ, hρ, (((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) (fun _ => ball x ρ)).2.2.2.2.2.2.2.2 k κ f
      (Eventually.of_forall fun _ => isOpen_ball)).1 fun a => hu a (Finset.mem_univ _)⟩
  · have := tendsto_pi_nhds.2 fun a => tendsto_of_tendstoSmoothLocally (h a) x hx
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp this

theorem tendstoSmoothLocally_neg {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => -f n x) (fun x => -g x) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_continuousLinearMap (-ContinuousLinearMap.id ℝ W) hf) (fun _ _ => by simp) (fun _ => by simp)

theorem tendstoSmoothLocally_sub {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x - f' n x) (fun x => g x - g' x) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_add hf (tendstoSmoothLocally_neg hg)) (fun _ _ => (sub_eq_add_neg _ _).symm)
    (fun _ => (sub_eq_add_neg _ _).symm)

theorem tendstoSmoothLocally_norm_sq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ‖f n x‖ ^ 2) (fun x => ‖g x‖ ^ 2) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_bilinear (innerSL ℝ) hf hf) (fun _ _ => real_inner_self_eq_norm_sq _)
    (fun _ => real_inner_self_eq_norm_sq _)

end GaugeInvariantConvergence
end MonopoleEquations
