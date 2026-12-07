import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace SmoothLocalConvergenceGaugeFields
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem locallyUniformContDiffBounded_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : LocallyUniformContDiffBounded (l : Filter ι) U f :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).1
theorem tendstoSmoothLocally_fderiv [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => fderiv ℝ (f n)) (fderiv ℝ g) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.1
theorem tendsto_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x)) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.1
theorem tendstoSmoothLocally_of_tendsto [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
    (hb : LocallyUniformContDiffBounded (l : Filter ι) U f) (ht : ∀ x ∈ U, Tendsto (fun n => f n x) (l : Filter ι) (𝓝 (g x))) :
    TendstoSmoothLocally (l : Filter ι) U f g :=
  ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).2.2 l hU hb ht

theorem uniformContDiffBound_ball_mono_fin_four [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} {x : RealFourSpace} {ρ ρ' : ℝ} {k : ℕ}
    (h : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f) (hρ : ρ' ≤ ρ) :
    UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ') k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) (fun _ => ball x ρ)).2.1 k k _ f h le_rfl
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_ball hρ⟩)

theorem exists_uniformContDiffBound_ball_pair [Fact UniformContDiffBoundClosure] {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'} (hf : LocallyUniformContDiffBounded (l : Filter ι) U f)
    (hg : LocallyUniformContDiffBounded (l : Filter ι) U g) (x : RealFourSpace) (hx : x ∈ U) (k : ℕ) :
    ∃ ρ > 0, UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f ∧ UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k g := by
  obtain ⟨ρ₁, h₁, u₁⟩ := hf x hx k
  obtain ⟨ρ₂, h₂, u₂⟩ := hg x hx k
  exact ⟨min ρ₁ ρ₂, lt_min h₁ h₂, uniformContDiffBound_ball_mono_fin_four u₁ (min_le_left _ _), uniformContDiffBound_ball_mono_fin_four u₂ (min_le_right _ _)⟩

theorem exists_uniformContDiffBound_ball_finset [Fact UniformContDiffBoundClosure] {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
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
    · exact uniformContDiffBound_ball_mono_fin_four hu' (min_le_right _ _)
    · exact uniformContDiffBound_ball_mono_fin_four (hu a ha) (min_le_left _ _)

theorem norm_iteratedFDeriv_zero_sub_eq (F G : RealFourSpace → W) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 F y - iteratedFDeriv ℝ 0 G y‖ = ‖F y - G y‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
end SmoothLocalConvergenceGaugeFields

namespace TendstoSmoothLocally
open SmoothLocalConvergenceGaugeFields
variable {ι W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem congr_of_forall_eq {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hf : ∀ n x, f n x = f' n x) (hg : ∀ x, g x = g' x) : TendstoSmoothLocally (l : Filter ι) U f' g' := by
  have e1 : f = f' := funext fun n => funext (hf n)
  have e2 : g = g' := funext hg
  subst e1 e2; exact h

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem add {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => (tendsto_of_tendstoSmoothLocally hf x hx).add (tendsto_of_tendstoSmoothLocally hg x hx))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_uniformContDiffBound_ball_pair (locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) (locallyUniformContDiffBounded_of_tendstoSmoothLocally hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) _).2.2.1 k f f' u u'⟩

theorem continuousLinearMap (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => L (f n x)) (fun x => L (g x)) := by
  refine tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => (L.continuous.tendsto _).comp (tendsto_of_tendstoSmoothLocally hf x hx))
  obtain ⟨ρ, hρ, u⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally hf x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' (l : Filter ι) _).2.2.2.1 k L f u⟩

theorem bilinear (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} {f' : ι → RealFourSpace → W'}
    {g' : RealFourSpace → W'} (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => B (f n x) (f' n x)) (fun x => B (g x) (g' x)) := by
  refine tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx =>
    (B.continuous₂.tendsto (g x, g' x)).comp ((tendsto_of_tendstoSmoothLocally hf x hx).prodMk_nhds (tendsto_of_tendstoSmoothLocally hg x hx)))
  obtain ⟨ρ, hρ, u, u'⟩ := exists_uniformContDiffBound_ball_pair (locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) (locallyUniformContDiffBounded_of_tendstoSmoothLocally hg) x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' (l : Filter ι) _).2.2.2.2.1 k B f f' u u'⟩

theorem const (hU : IsOpen U) (c : W) : TendstoSmoothLocally (l : Filter ι) U (fun _ _ => c) (fun _ => c) :=
  tendstoSmoothLocally_of_tendsto hU (fun x _ k => ⟨1, one_pos, ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W (l : Filter ι) (fun _ => ball x 1) k
    (fun _ _ => c)).2.2 univ (closedBall x 1) (fun _ => c) isOpen_univ (isCompact_closedBall x 1)
    (subset_univ _) contDiffOn_const (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)⟩)
    (fun _ _ => tendsto_const_nhds)

theorem sum {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W} {g : κ → RealFourSpace → W} (hU : IsOpen U)
    (h : ∀ a ∈ S, TendstoSmoothLocally (l : Filter ι) U (f a) (g a)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ∑ a ∈ S, f a n x) (fun x => ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const hU 0
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    exact add (h b (Finset.mem_insert_self _ _)) (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem piLp {κ : Type} [Fintype κ] {f : ι → RealFourSpace → PiLp 2 (fun _ : κ => W)}
    {g : RealFourSpace → PiLp 2 (fun _ : κ => W)} (hU : IsOpen U)
    (h : ∀ a, TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x a) (fun x => g x a)) :
    TendstoSmoothLocally (l : Filter ι) U f g := by
  refine tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun x hx => ?_)
  · obtain ⟨ρ, hρ, hu⟩ := exists_uniformContDiffBound_ball_finset Finset.univ (fun a _ => locallyUniformContDiffBounded_of_tendstoSmoothLocally (h a)) x hx k
    exact ⟨ρ, hρ, (((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) (fun _ => ball x ρ)).2.2.2.2.2.2.2.2 k κ f
      (Eventually.of_forall fun _ => isOpen_ball)).1 fun a => hu a (Finset.mem_univ _)⟩
  · have := tendsto_pi_nhds.2 fun a => tendsto_of_tendstoSmoothLocally (h a) x hx
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp this

theorem comp_contDiffOn {O : Set W} {φ : W → W'} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O)
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hgO : MapsTo g U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ (f n x)) (fun x => φ (g x)) := by
  refine tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx =>
    ((hφ.continuousOn.continuousAt (hO.mem_nhds (hgO hx))).tendsto).comp (tendsto_of_tendstoSmoothLocally hf x hx))
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO (g x) (hgO hx)
  have hgc : ContinuousAt g x := hf.contDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds hx)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hgc (ε / 4) (by positivity)
  obtain ⟨ρ₁, h₁, u₁⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally hf x hx k
  obtain ⟨ρ₂, h₂, hc⟩ := hf.tendsto_iteratedFDeriv x hx 0
  have hev := hc (ε / 4) (by positivity)
  have hρ : 0 < min (min ρ₁ ρ₂) δ := lt_min (lt_min h₁ h₂) hδ
  refine ⟨_, hρ, ?_⟩
  have hK : closedBall (g x) (ε / 2) ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans hεO
  refine ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W' (l : Filter ι) (fun _ => ball x (min (min ρ₁ ρ₂) δ)) k f).2.1
    O (closedBall (g x) (ε / 2)) φ hO (isCompact_closedBall _ _) hK hφ
    (uniformContDiffBound_ball_mono_fin_four u₁ ((min_le_left _ _).trans (min_le_left _ _))) (hev.mono fun n hn y hy => ?_)
  have hy' : dist y x < min (min ρ₁ ρ₂) δ := mem_ball.1 hy
  have hy2 : y ∈ ball x ρ₂ := mem_ball.2 (lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 : ‖f n y - g y‖ ≤ ε / 4 := by
    have := hn.2 0 le_rfl y hy2
    rwa [norm_iteratedFDeriv_zero_sub_eq] at this
  have h2 : dist (g y) (g x) < ε / 4 := hδg (lt_of_lt_of_le hy' (min_le_right _ _))
  rw [mem_closedBall]
  calc dist (f n y) (g x) ≤ dist (f n y) (g y) + dist (g y) (g x) := dist_triangle _ _ _
    _ ≤ ε / 2 := by rw [dist_eq_norm]; linarith

theorem neg {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => -f n x) (fun x => -g x) :=
  (hf.continuousLinearMap (-ContinuousLinearMap.id ℝ W)).congr_of_forall_eq (fun _ _ => by simp) (fun _ => by simp)

theorem sub {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x - f' n x) (fun x => g x - g' x) :=
  (hf.add hg.neg).congr_of_forall_eq (fun _ _ => (sub_eq_add_neg _ _).symm) (fun _ => (sub_eq_add_neg _ _).symm)

theorem smul {a : ι → RealFourSpace → ℝ} {b : RealFourSpace → ℝ} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (ha : TendstoSmoothLocally (l : Filter ι) U a b) (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => a n x • f n x) (fun x => b x • g x) :=
  (ha.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf).congr_of_forall_eq (fun _ _ => by simp) (fun _ => by simp)

theorem norm_sq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ‖f n x‖ ^ 2) (fun x => ‖g x‖ ^ 2) :=
  (hf.bilinear (innerSL ℝ) hf).congr_of_forall_eq (fun _ _ => real_inner_self_eq_norm_sq _)
    (fun _ => real_inner_self_eq_norm_sq _)

end TendstoSmoothLocally
end MonopoleEquations
