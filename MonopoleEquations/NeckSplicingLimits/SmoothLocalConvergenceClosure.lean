import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.NeckSplicingLimits.SmoothLocalConvergenceOperations
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceOperations
variable {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {l : Ultrafilter ι} {U : Set E}
variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem comp (f : ι → E → W) (f' : E → W) (O : Set W) (φ : ι → W → W') (φ' : W → W')
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hφ : TendstoSmoothLocally (l : Filter ι) O φ φ') (hm : MapsTo f' U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ n (f n x)) fun x => φ' (f' x) := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_)
    (fun x hx => tendsto_apply_of_tendstoSmoothLocally φ φ' (fun n => f n x) (f' x) hφ (hm hx) (tendsto_apply hf x hx))
  obtain ⟨σ, hσ, uφ⟩ := locallyUniformContDiffBounded hφ (f' x) (hm hx) (k + 1)
  have hgc : ContinuousAt f' x := hf.contDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds hx)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hgc (σ / 4) (by positivity)
  obtain ⟨ρ₁, h₁, u₁⟩ := locallyUniformContDiffBounded hf x hx (k + 1)
  obtain ⟨ρ₂, h₂, hc⟩ := hf.tendsto_iteratedFDeriv x hx 0
  have hev := hc (σ / 4) (by positivity)
  have hρ : 0 < min (min ρ₁ ρ₂) δ := lt_min (lt_min h₁ h₂) hδ
  have uf : UniformContDiffBound (l : Filter ι) (fun _ => ball x (min (min ρ₁ ρ₂) δ)) (k + 1) f :=
    uniformContDiffBound_ball_mono u₁ ((min_le_left _ _).trans (min_le_left _ _))
  have ud := ((((Fact.out : UniformContDiffBoundClosure) ι E W W W (l : Filter ι)
    (fun _ => ball x (min (min ρ₁ ρ₂) δ))).2.2.2.2.2.2.1 k f).1 uf).2
  obtain ⟨C, hC⟩ := uf
  have hev2 : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (f n) (ball x (min (min ρ₁ ρ₂) δ)) ∧
      MapsTo (f n) (ball x (min (min ρ₁ ρ₂) δ)) (ball (f' x) σ) := by
    refine (hC.and hev).mono fun n hn => ⟨hn.1.2.1, fun y hy => ?_⟩
    have hy' : dist y x < min (min ρ₁ ρ₂) δ := mem_ball.1 hy
    have hy2 : y ∈ ball x ρ₂ :=
      mem_ball.2 (lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_right _ _)))
    have h1 : ‖f n y - f' y‖ ≤ σ / 4 := by
      have := hn.2.2 0 le_rfl y hy2
      rwa [norm_iteratedFDeriv_zero_sub] at this
    have h2 : dist (f' y) (f' x) < σ / 4 := hδg (lt_of_lt_of_le hy' (min_le_right _ _))
    rw [mem_ball]
    calc dist (f n y) (f' x) ≤ dist (f n y) (f' y) + dist (f' y) (f' x) := dist_triangle _ _ _
      _ < σ := by rw [dist_eq_norm]; linarith
  have := ((Fact.out : UniformContDiffBoundComp) ι E W W' (l : Filter ι) (fun _ => ball x (min (min ρ₁ ρ₂) δ)) k f).1
    (fun _ => ball (f' x) σ) φ ud hev2 uφ
  exact ⟨_, hρ, uniformContDiffBound_mono_order this isOpen_ball (Nat.le_succ k)⟩

theorem continuousLinearMap_comp (L : W →L[ℝ] W') {f : ι → E → W} {g : E → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => L (f n x)) (fun x => L (g x)) := by
  refine of_locallyUniformContDiffBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx => (L.continuous.tendsto _).comp (tendsto_apply hf x hx))
  obtain ⟨ρ, hρ, u⟩ := locallyUniformContDiffBounded hf x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι E W W' W' (l : Filter ι) _).2.2.2.1 k L f u⟩

theorem finset_sum {κ : Type} (S : Finset κ) {f : κ → ι → E → W} {g : κ → E → W} (hU : IsOpen U)
    (h : ∀ a ∈ S, TendstoSmoothLocally (l : Filter ι) U (f a) (g a)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ∑ a ∈ S, f a n x) (fun x => ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendstoSmoothLocally_fun_const_of_tendsto (fun _ => (0 : W)) 0 hU tendsto_const_nhds
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    exact tendstoSmoothLocally_add _ _ _ _ (h b (Finset.mem_insert_self _ _))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem pi_iff_forall_apply (κ : Type) [Fintype κ] (f : ι → E → κ → W) (f' : E → κ → W) (hU : IsOpen U) :
    TendstoSmoothLocally (l : Filter ι) U f f' ↔ ∀ a, TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x a) fun x => f' x a := by
  classical
  constructor
  · intro h a
    exact continuousLinearMap_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => W) a) h
  · intro h
    have hs := finset_sum (Finset.univ : Finset κ) (f := fun a n x => Pi.single a (f n x a))
      (g := fun a x => Pi.single a (f' x a)) hU
      (fun a _ => continuousLinearMap_comp (ContinuousLinearMap.single ℝ (fun _ : κ => W) a) (h a))
    simpa only [Finset.univ_sum_single] using hs

theorem smul_zero_of_tendsto_zero (f : ι → E → W) (c : ι → ℝ) (hU : IsOpen U) (hb : LocallyUniformContDiffBounded (l : Filter ι) U f)
    (hc : Tendsto c (l : Filter ι) (𝓝 0)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => c n • f n x) fun _ => 0 := by
  refine of_locallyUniformContDiffBounded_of_tendsto hU (fun x hx k => ?_) (fun x hx => ?_)
  · obtain ⟨ρ, hρ, u⟩ := hb x hx k
    have hc1 : ∀ᶠ n in (l : Filter ι), ‖c n‖ ≤ 1 := by
      have := (continuous_norm.tendsto (0 : ℝ)).comp hc
      refine (this.eventually (gt_mem_nhds (?_ : ‖(0 : ℝ)‖ < 1))).mono fun n hn => hn.le
      simp
    have uc := uniformContDiffBound_const (l := l) (isOpen_ball (x := x) (ε := ρ)) k 1 zero_le_one hc1
    have := ((Fact.out : UniformContDiffBoundClosure) ι E ℝ W W (l : Filter ι) _).2.2.2.2.1 k
      (ContinuousLinearMap.lsmul ℝ ℝ) _ f uc u
    exact ⟨ρ, hρ, by simpa using this⟩
  · obtain ⟨ρ, hρ, C, hC⟩ := hb x hx 0
    have hB : IsBoundedUnder (· ≤ ·) (l : Filter ι) (norm ∘ fun n => f n x) := by
      refine ⟨C, eventually_map.2 (hC.mono fun n hn => ?_)⟩
      have := hn.2.2 0 le_rfl x (mem_ball_self hρ)
      rwa [norm_iteratedFDeriv_zero] at this
    exact hc.zero_smul_isBoundedUnder_le hB

end SmoothLocalConvergenceOperations

theorem tendstoSmoothLocallyClosureProperties [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : TendstoSmoothLocallyClosureProperties := by
  intro ι E W W' W'' _ _ _ _ _ _ _ _ _ _ _ _ l U
  exact ⟨SmoothLocalConvergenceOperations.tendstoSmoothLocally_congr, SmoothLocalConvergenceOperations.tendstoSmoothLocally_const, SmoothLocalConvergenceOperations.tendstoSmoothLocally_fun_const_of_tendsto,
    fun f f' g g' hf hg => ⟨SmoothLocalConvergenceOperations.tendstoSmoothLocally_prodMk f f' g g' hf hg, SmoothLocalConvergenceOperations.tendstoSmoothLocally_bilinear f f' g g' hf hg⟩,
    SmoothLocalConvergenceOperations.tendstoSmoothLocally_add, SmoothLocalConvergenceOperations.comp, SmoothLocalConvergenceOperations.tendstoSmoothLocally_of_locally, SmoothLocalConvergenceOperations.pi_iff_forall_apply, SmoothLocalConvergenceOperations.smul_zero_of_tendsto_zero, SmoothLocalConvergenceOperations.tendsto_apply_of_tendstoSmoothLocally⟩

instance instFactTendstoSmoothLocallyClosureProperties [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] :
    Fact TendstoSmoothLocallyClosureProperties := ⟨tendstoSmoothLocallyClosureProperties⟩

end MonopoleEquations
