import MonopoleEquations.LinearizationLimits.FirstOrderOperatorIntegralJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorJetEstimates

section
variable {ι A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {l : Filter ι} {U : Set RealFourSpace} {x : RealFourSpace}

theorem eventually_nhdsGT_le {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ ρ := by
  filter_upwards [Ioc_mem_nhdsGT hρ] with r hr using hr.2

theorem eventually_nhdsGT_ball_subset (hU : IsOpen U) (hx : x ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x r ⊆ U := by
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hU x hx
  filter_upwards [eventually_nhdsGT_le hρ] with r hr using (ball_subset_ball hr).trans h

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {y : RealFourSpace} {c : ℝ}
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F y‖ ≤ c) : jetNormSq k F y ≤ (k + 1) * c ^ 2 := by
  simpa using jetNormSq_le_of_forall_norm_iteratedFDeriv_le (F := F) (k := k) (x := y) (c := c) zero_le_one (by simpa using h)

theorem iteratedFDeriv_sub_apply_of_contDiffOn {V : Set RealFourSpace} (hV : IsOpen V) {f g : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiffOn ℝ ∞ g V) {y : RealFourSpace} (hy : y ∈ V) (j : ℕ) :
    iteratedFDeriv ℝ j (f - g) y = iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y :=
  iteratedFDeriv_sub_apply ((hf.contDiffAt (hV.mem_nhds hy)).of_le (mod_cast le_top))
    ((hg.contDiffAt (hV.mem_nhds hy)).of_le (mod_cast le_top))

theorem jetNormSq_sub_comm (k : ℕ) (f g : RealFourSpace → A) (y : RealFourSpace) : jetNormSq k (f - g) y = jetNormSq k (g - f) y := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub g f, iteratedFDeriv_neg_apply, norm_neg]

theorem eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally {f : ι → RealFourSpace → A} {g : RealFourSpace → A} (h : TendstoSmoothLocally l U f g) (hx : x ∈ U) (k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x r) ∧
      ∀ y ∈ ball x r, jetNormSq k (g - f n) y ≤ ε := by
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  filter_upwards [eventually_nhdsGT_le hρ, eventually_nhdsGT_ball_subset h.isOpen hx] with r hr hrU ε hε
  have hk : (0 : ℝ) < k + 1 := by positivity
  filter_upwards [hc (√(ε / (k + 1))) (by positivity)] with n hn
  have s := hn.1.mono (ball_subset_ball hr)
  refine ⟨s, fun y hy => (jetNormSq_le_of_norm_iteratedFDeriv_le (c := √(ε / (k + 1))) fun j hj => ?_).trans_eq ?_⟩
  · rw [iteratedFDeriv_sub_apply_of_contDiffOn isOpen_ball (h.contDiffOn.mono hrU) s hy, norm_sub_rev]
    exact hn.2 j hj y (ball_subset_ball hr hy)
  · rw [Real.sq_sqrt (by positivity)]; field_simp

theorem eventually_nhdsGT_contDiffOn_ball {f : ι → RealFourSpace → A} (h : EventuallySmoothNear l f U) (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x r) := by
  obtain ⟨ρ, hρ, hc⟩ := h x hx
  filter_upwards [eventually_nhdsGT_le hρ] with r hr
  filter_upwards [hc] with n hn using hn.mono (ball_subset_ball hr)

theorem eventually_nhdsGT_exists_jetNormSq_le {f : ι → RealFourSpace → A} (h : LocallyUniformContDiffBounded l U f) (hx : x ∈ U) (k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ C, ∀ᶠ n in l, ∀ y ∈ ball x r, jetNormSq k (f n) y ≤ C := by
  obtain ⟨ρ, hρ, C, hc⟩ := h x hx k
  filter_upwards [eventually_nhdsGT_le hρ] with r hr
  refine ⟨(k + 1) * C ^ 2, ?_⟩
  filter_upwards [hc] with n hn y hy using jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj => hn.2.2 j hj y (ball_subset_ball hr hy)

theorem nest_closedBall_third_closedBall_half_ball (x : RealFourSpace) {r : ℝ} (hr : 0 < r) :
    CompactNesting (closedBall x (r / 3)) (closedBall x (r / 2)) (ball x r) :=
  ⟨isCompact_closedBall _ _, isCompact_closedBall _ _, isOpen_ball,
    (closedBall_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball),
    closedBall_subset_ball (by linarith)⟩
end

theorem frameOperator_sub_eventuallyEq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {V : Set RealFourSpace} (hV : IsOpen V) (γ : Fin 4 → W →L[ℝ] W')
    (e e' : Frame) (b b' : RealFourSpace → W →L[ℝ] W') {f f' : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f V)
    (hf' : ContDiffOn ℝ ∞ f' V) {x : RealFourSpace} (hx : x ∈ V) : firstOrderOperatorWithPotential e γ b (f - f') =ᶠ[𝓝 x]
      fun y => (firstOrderOperatorWithPotential e γ b f - firstOrderOperatorWithPotential e' γ b' f') y + firstOrderOperatorWithPotential (e' - e) γ (b' - b) f' y := by
  filter_upwards [hV.mem_nhds hx] with y hy
  have d1 : DifferentiableAt ℝ f y := (hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ f' y := (hf'.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  simp only [firstOrderOperator_eq, Pi.sub_apply, fderiv_sub d1 d2, map_sub, ContinuousLinearMap.sub_apply]
  abel

end FirstOrderOperatorJetEstimates

open FirstOrderOperatorJetEstimates in
theorem localEllipticRegularity [Fact InteriorEllipticEstimate] [Fact FlatPointwiseJetBound] : InteriorEllipticRegularity := by
  intro W _ _ _ W' _ _ _ ι l U e e' γ b b' f hγ he' he hb hf
  have hU := he'.isOpen
  have hsm : ∀ {x r}, ball x r ⊆ U → e'.IsSmoothOn (ball x r) := fun h =>
    ⟨isOpen_ball, he'.contDiffOn.mono h, fun y hy => he'.isInvertible y (h hy)⟩
  refine ⟨fun hc hL x hx k => ?_, fun f' hf' hc hL => ⟨hU, hf', fun x hx k => ?_⟩⟩
  · obtain ⟨r, ⟨⟨⟨⟨hrU, h1⟩, h2⟩, h3⟩, ⟨M, h4⟩⟩, hr⟩ := ((((((eventually_nhdsGT_ball_subset hU hx).and (eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally he hx (k + 4))).and
      (eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally hb hx (k + 4))).and (eventually_nhdsGT_contDiffOn_ball hf hx)).and (eventually_nhdsGT_exists_jetNormSq_le hc hx (k + 4))).and
      self_mem_nhdsWithin).exists
    have hr : 0 < r := hr
    have N := nest_closedBall_third_closedBall_half_ball x hr
    obtain ⟨δ, hδ, C, hC, h⟩ := exists_jetNormSq_le_of_near (hsm hrU) (hb.contDiffOn.mono hrU) hγ k N
    obtain ⟨L, hL⟩ := hL _ (N.subset_open.trans hrU) N.isCompact_outer
    refine ⟨r / 3, by positivity, √(C * (volume.real (closedBall x (r / 2)) * M + L)), ?_⟩
    filter_upwards [h1 δ hδ, h2 δ hδ, h3, h4, hL] with n n1 n2 n3 n4 n5
    refine ⟨isOpen_ball, n3.mono (ball_subset_ball (by linarith)), fun j hj y hy => ?_⟩
    refine (norm_iteratedFDeriv_le_sqrt_jetNormSq hj _ _).trans (Real.sqrt_le_sqrt ?_)
    refine (h _ _ _ n1.1 n2.1 n3 (fun z hz => ⟨n1.2 z (N.subset_open hz), n2.2 z (N.subset_open hz)⟩) y
      (ball_subset_closedBall hy)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact add_le_add (integralJetNormSq_le_volume_mul N.isCompact_outer fun z hz => n4 z (N.subset_open hz)) n5
  · obtain ⟨r, ⟨⟨⟨⟨hrU, h1⟩, h2⟩, h3⟩, h4⟩, hr⟩ := ((((((eventually_nhdsGT_ball_subset hU hx).and (eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally he hx (k + 4))).and
      (eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally hb hx (k + 4))).and (eventually_nhdsGT_contDiffOn_ball hf hx)).and (eventually_nhdsGT_jetNormSq_sub_le_of_tendstoSmoothLocally hc hx (k + 4))).and
      self_mem_nhdsWithin).exists
    have hr : 0 < r := hr
    have N := nest_closedBall_third_closedBall_half_ball x hr
    have sf' := hf'.mono hrU
    obtain ⟨δ, hδ, C, hC, h⟩ := exists_jetNormSq_le_of_near (hsm hrU) (hb.contDiffOn.mono hrU) hγ k N
    have hL := hL _ (N.subset_open.trans hrU) N.isCompact_outer
    obtain ⟨C1, hC1, hcop⟩ := exists_jetNormSq_firstOrderOperator_le N.isCompact_outer N.isOpen N.subset_open γ (k + 4)
    obtain ⟨M, hM, hMf⟩ := exists_bound_jetNormSq_on_compact N.isCompact_outer N.isOpen N.subset_open sf' (k + 4 + 1)
    refine ⟨r / 3, by positivity, fun ε hε => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v = volume.real (closedBall x (r / 2)) := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := hv ▸ measureReal_nonneg
    obtain ⟨T, hT⟩ : ∃ T, T = C * (v * (2 + 2 * (C1 * M)) + 1) := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    obtain ⟨η, hη, hηT⟩ : ∃ η : ℝ, 0 < η ∧ η * (T + 1) = ε ^ 2 :=
      ⟨ε ^ 2 / (T + 1), by positivity, by field_simp⟩
    filter_upwards [h1 δ hδ, h2 δ hδ, h1 η hη, h2 η hη, h3, h4 η hη, hL.eventually (ge_mem_nhds hη)]
      with n n1 n2 m1 m2 n3 n4 n5
    refine ⟨n3.mono (ball_subset_ball (by linarith)), fun j hj y hy => ?_⟩
    rw [← iteratedFDeriv_sub_apply_of_contDiffOn isOpen_ball n3 sf' (ball_subset_ball (by linarith) hy)]
    refine (norm_iteratedFDeriv_le_sqrt_jetNormSq hj _ _).trans (Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩)
    have a1 := h _ _ (f n - f') n1.1 n2.1 (n3.sub sf')
      (fun z hz => ⟨n1.2 z (N.subset_open hz), n2.2 z (N.subset_open hz)⟩) y (ball_subset_closedBall hy)
    have se : ContDiffOn ℝ ∞ (e' - e n) (ball x r) := (he'.contDiffOn.mono hrU).sub n1.1
    have sb : ContDiffOn ℝ ∞ (b' - b n) (ball x r) := (hb.contDiffOn.mono hrU).sub n2.1
    have a2 : integralJetNormSq (closedBall x (r / 2)) (k + 4) (firstOrderOperatorWithPotential (e n) γ (b n) (f n - f')) ≤
        v * (2 * η + 2 * (C1 * η * M)) := by
      rw [hv]
      refine integralJetNormSq_le_volume_mul N.isCompact_outer fun z hz => ?_
      have hz' := N.subset_open hz
      rw [jetNormSq_congr_of_eventuallyEq (frameOperator_sub_eventuallyEq isOpen_ball γ (e n) e' (b n) b' n3 sf' hz')]
      have s1 : ContDiffOn ℝ ∞ (firstOrderOperatorWithPotential (e n) γ (b n) (f n) - firstOrderOperatorWithPotential e' γ b' f') (ball x r) :=
        n4.1.sub (hc.contDiffOn.mono hrU)
      refine (jetNormSq_add_le isOpen_ball _ s1 (contDiffOn_firstOrderOperator_of_contDiffOn isOpen_ball se sb sf') hz').trans ?_
      have b1 := n4.2 z hz'
      rw [jetNormSq_sub_comm] at b1
      have b2 := (hcop _ _ f' se sb sf' z hz η (m1.2 z hz') (m2.2 z hz')).trans
        (mul_le_mul_of_nonneg_left (hMf z hz) (by positivity))
      linarith
    have a3 := a1.trans (mul_le_mul_of_nonneg_left (add_le_add a2 n5) hC)
    rw [← hηT, hT]
    linarith

instance instFactInteriorEllipticRegularity [Fact InteriorEllipticEstimate] [Fact FlatPointwiseJetBound] : Fact InteriorEllipticRegularity :=
  ⟨localEllipticRegularity⟩

end MonopoleEquations
