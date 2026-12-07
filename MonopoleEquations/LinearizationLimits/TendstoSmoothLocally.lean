import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {U : Set RealFourSpace}

theorem tendstoSmoothLocally_congr {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally l U f g)
    (hf : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, EqOn (f' n) (f n) (ball x ρ)) (hg : EqOn g' g U) :
    TendstoSmoothLocally l U f' g' := by
  refine ⟨h.isOpen, h.contDiffOn.congr hg, fun x hx k => ?_⟩
  obtain ⟨ρ1, h1, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ0, h0, he⟩ := hf x hx
  obtain ⟨ρ2, h2, hU⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  refine ⟨min ρ1 (min ρ0 ρ2), lt_min h1 (lt_min h0 h2), fun ε hε => ?_⟩
  have s1 : ball x (min ρ1 (min ρ0 ρ2)) ⊆ ball x ρ1 := ball_subset_ball (min_le_left _ _)
  have s0 : ball x (min ρ1 (min ρ0 ρ2)) ⊆ ball x ρ0 :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have s2 : ball x (min ρ1 (min ρ0 ρ2)) ⊆ U :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hU
  filter_upwards [hc ε hε, he] with n hn he'
  refine ⟨(hn.1.mono s1).congr (fun y hy => he' (s0 hy)), fun j hj y hy => ?_⟩
  have e1 : iteratedFDeriv ℝ j (f' n) y = iteratedFDeriv ℝ j (f n) y := by
    have : f' n =ᶠ[𝓝 y] f n :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) (fun z hz => he' (s0 hz))
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  have e2 : iteratedFDeriv ℝ j g' y = iteratedFDeriv ℝ j g y := by
    have : g' =ᶠ[𝓝 y] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) (fun z hz => hg (s2 hz))
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  rw [e1, e2]; exact hn.2 j hj y (s1 hy)

theorem tendstoSmoothLocally_of_local {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ TendstoSmoothLocally l V f g) : TendstoSmoothLocally l U f g :=
  ⟨hU, hg, fun x hx k => by obtain ⟨V, -, hxV, hV⟩ := h x hx; exact hV.tendsto_iteratedFDeriv x hxV k⟩

theorem tendstoSmoothLocally_const {g : RealFourSpace → W} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    TendstoSmoothLocally l U (fun _ => g) g := by
  refine ⟨hU, hg, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ρ, hρ, fun ε hε => Eventually.of_forall fun _ =>
    ⟨hg.mono hs, fun j _ y _ => by simp only [sub_self, norm_zero]; exact hε.le⟩⟩

theorem tendstoSmoothLocally_mono {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) {U' : Set RealFourSpace} (hU' : IsOpen U')
    (hs : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩

theorem eventually_continuousOn_of_isCompact {f : ι → RealFourSpace → W} (h : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, ContinuousOn (f n) (ball x ρ))
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) : ∀ᶠ n in l, ContinuousOn (f n) K := by
  choose ρ hρ hev using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (ρ x (hKU hx)))
    (fun x hx => ball_mem_nhds x (hρ x (hKU hx)))
  have hall : ∀ᶠ n in l, ∀ i ∈ t, ContinuousOn (f n) (ball (i : RealFourSpace) (ρ i (hKU i.2))) :=
    (t.eventually_all).2 fun i _ => hev i (hKU i.2)
  filter_upwards [hall] with n hn
  intro y hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  exact ((hn i hi).continuousAt (isOpen_ball.mem_nhds hyi)).continuousWithinAt

end

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem tendstoSmoothLocally_clm_of_apply [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {L : ι → RealFourSpace → (W →L[ℝ] W')}
    {L' : RealFourSpace → (W →L[ℝ] W')} (hU : IsOpen U)
    (h : ∀ v, TendstoSmoothLocally (l : Filter ι) U (fun n y => L n y v) (fun y => L' y v)) :
    TendstoSmoothLocally (l : Filter ι) U L L' := by
  classical
  let b := Module.finBasis ℝ W
  let φ : Fin (Module.finrank ℝ W) → (W →L[ℝ] ℝ) := fun k => LinearMap.toContinuousLinearMap (b.coord k)
  have hk : ∀ k, TendstoSmoothLocally (l : Filter ι) U (fun n y => ContinuousLinearMap.smulRightL ℝ W W' (φ k) (L n y (b k)))
      (fun y => ContinuousLinearMap.smulRightL ℝ W W' (φ k) (L' y (b k))) := fun k =>
    (h (b k)).continuousLinearMap (ContinuousLinearMap.smulRightL ℝ W W' (φ k))
  have hs := TendstoSmoothLocally.sum Finset.univ hU (fun k _ => hk k)
  have key : ∀ M : W →L[ℝ] W', ∑ k, ContinuousLinearMap.smulRightL ℝ W W' (φ k) (M (b k)) = M := by
    intro M; ext v
    simp [φ]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum]; simp only [map_smul]
  exact hs.congr_of_forall_eq (fun n y => key _) (fun y => key _)

end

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

theorem tendstoSmoothLocally_of_contDiffOn_prod [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {U : Set RealFourSpace} (hU : IsOpen U) (F : ℝ × RealFourSpace → W)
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

end ShiftedInverseConvergence
end MonopoleEquations
