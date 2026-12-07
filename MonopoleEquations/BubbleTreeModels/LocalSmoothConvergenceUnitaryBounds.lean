import MonopoleEquations.BubbleTreeModels.IntegralConvergenceAwayFromFinset
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem tendsto_apply_of_tendstoSmoothLocally {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    {x : ι → E} {x₀ : E} (hx₀ : x₀ ∈ U) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => f n (x n)) l (𝓝 (g x₀)) := by
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x₀ hx₀ 0
  have hg : Tendsto (fun n => g (x n)) l (𝓝 (g x₀)) :=
    (h.contDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds hx₀)).tendsto.comp hx
  have h0 : Tendsto (fun n => f n (x n) - g (x n)) l (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [H (ε / 2) (by linarith), hx (ball_mem_nhds x₀ hρ)] with n hn hb
    have := hn.2 0 le_rfl (x n) hb
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at this
    simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at this
    linarith
  simpa using h0.add hg

theorem tendstoSmoothLocally_mono {l : Filter ι} {U O : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hO : IsOpen O) (hs : O ⊆ U) : TendstoSmoothLocally l O f g :=
  ⟨hO, h.contDiffOn.mono hs, fun x hx => h.tendsto_iteratedFDeriv x (hs hx)⟩

theorem eventually_forall_mem_of_isCompact {l : Filter ι} {K : Set E} (hK : IsCompact K) {Q : ι → E → Prop}
    (h : ∀ x ∈ K, ∃ ρ > 0, ∀ᶠ n in l, ∀ y ∈ ball x ρ, Q n y) : ∀ᶠ n in l, ∀ y ∈ K, Q n y := by
  choose! ρ hρ hQ using h
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  filter_upwards [(Finset.eventually_all t).2 fun x hx => hQ x (htK x hx)] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact hn x hx y hyx

theorem exists_norm_le_of_tendstoSmoothLocally {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ M, ∀ᶠ n in l, ∀ y ∈ K, ‖f n y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hKU)
  refine ⟨M + 1, ?_⟩
  have := eventually_forall_mem_of_isCompact (Q := fun n y => y ∈ K → ‖f n y‖ ≤ M + 1) hK fun x hx => by
    obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x (hKU hx) 0
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H 1 one_pos] with n hn y hy hyK
    have h1 := hn.2 0 le_rfl y hy
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at h1
    simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
    have h2 := norm_le_norm_add_norm_sub' (f n y) (g y)
    linarith [hM y hyK]
  filter_upwards [this] with n hn y hy
  exact hn y hy hy

end

variable (P : QuaternionicRepresentation r s V)

theorem norm_groupAction_of_mem_unitary (hP : P.IsQuaternionicUnitary) {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (w : V) :
    ‖P.groupAction u w‖ = ‖w‖ := by
  have h : ⟪P.groupAction u w, P.groupAction u w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, hu.1,
      hP.groupAction_one, ContinuousLinearMap.one_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (P.groupAction u w), norm_nonneg w, sq_nonneg (‖P.groupAction u w‖ - ‖w‖),
    sq_nonneg (‖P.groupAction u w‖ + ‖w‖)]

theorem inner_groupAction_le_of_mem_unitary (hP : P.IsQuaternionicUnitary) {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) :
    |⟪v, P.groupAction u w⟫| ≤ ‖v‖ * ‖w‖ := by
  have := abs_real_inner_le_norm v (P.groupAction u w)
  rwa [norm_groupAction_of_mem_unitary P hP hu] at this

theorem groupAction_star_mul_eq_comp (hP : P.IsQuaternionicUnitary) {p g hy hz : GaugeAmbientAlgebra r s} (hyu : hy ∈ unitary (GaugeAmbientAlgebra r s))
    (hzu : hz ∈ unitary (GaugeAmbientAlgebra r s)) (w : V) :
    P.groupAction (star (p * g)) w =
      P.groupAction (star (hy * g)) (P.groupAction (star (hz * p * star hy)) (P.groupAction hz w)) := by
  simp only [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul]
  congr 2
  simp only [star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star hy) hy, hyu.1, one_mul,
    hzu.1, mul_one]

theorem continuous_mul_of_tsupport_subset {f g : RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hf : Continuous f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) : Continuous fun x => f x * g x := by
  refine (hf.continuousOn.mul hg).continuous_of_tsupport_subset hU ?_
  exact (tsupport_mul_subset_left).trans hfU

end SampleFunctionalConvergence
end MonopoleEquations
