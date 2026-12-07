import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PinnedSolutionLocalEstimates

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isEquivariantPointwisePerturbation_add {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {N N' : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (h : IsEquivariantPointwisePerturbation B N)
    (h' : IsEquivariantPointwisePerturbation B N') : IsEquivariantPointwisePerturbation B (fun s => N s + N' s) := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · exact (h.isSmoothFibreMapFamily.contDiffOn a).add (h'.isSmoothFibreMapFamily.contDiffOn a)
  · simp only [Pi.add_apply, map_add, h.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, h'.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v]
  · simp only [Pi.add_apply, h.apply_groupAction_eq t a x hx g hg v, h'.apply_groupAction_eq t a x hx g hg v, FibreAlgebra.actOnEquation, WithLp.add_fst,
      WithLp.add_snd, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem contDiffOn_localize_prod [IsManifold (𝓡 4) ∞ X] {F : ℝ → X → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => F z.1 z.2)) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒜.localize (F z.1) a z.2) (univ ×ˢ 𝒜.chartTarget a) := by
  have h1 := (hF.contMDiffOn (s := Set.univ)).comp (contMDiffOn_fst.prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)).comp
        (contMDiffOn_snd (s := Set.univ ×ˢ 𝒜.chartTarget a)) fun z hz => hz.2))
      (fun _ _ => Set.mem_univ _)
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h1
end

theorem exists_uniform_bound_iteratedFDeriv_slice [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × RealFourSpace → W}
    {U : Set RealFourSpace} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {x : RealFourSpace} {ρ : ℝ}
    (hρ : closedBall x ρ ⊆ U) (k : ℕ) :
    ∃ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ρ, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => F (s, y)) y‖ ≤ K := by
  have hUB : UniformContDiffBoundComp := Fact.out
  have hUC : UniformContDiffBoundClosure := Fact.out
  set l : Filter ℝ := 𝓟 (Icc 0 1) with hl
  set O : Set (ℝ × RealFourSpace) := Ioo (-1) 2 ×ˢ ball x ρ with hO
  have hOo : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have h3 := (hUB ℝ (ℝ × RealFourSpace) W W l (fun _ => O) (k + 1) (fun _ => F)).2.2 (univ ×ˢ U)
    (Icc (-1) 2 ×ˢ closedBall x ρ) F (isOpen_univ.prod hU) (isCompact_Icc.prod (isCompact_closedBall x ρ))
    (prod_mono (subset_univ _) hρ) hF
    (Filter.Eventually.of_forall fun _ => ⟨hOo, prod_mono Ioo_subset_Icc_self ball_subset_closedBall⟩)
  have hd0 := (hUB ℝ RealFourSpace (RealFourSpace →L[ℝ] ℝ × RealFourSpace) (RealFourSpace →L[ℝ] ℝ × RealFourSpace) l (fun _ => ball x ρ) k
    (fun _ _ => ContinuousLinearMap.inr ℝ ℝ RealFourSpace)).2.2 univ (closedBall x ρ)
    (fun _ => ContinuousLinearMap.inr ℝ ℝ RealFourSpace) isOpen_univ (isCompact_closedBall x ρ) (subset_univ _)
    contDiffOn_const (Filter.Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
  have hd : UniformContDiffBound l (fun _ => ball x ρ) k (fun n => fderiv ℝ (fun y : RealFourSpace => (n, y))) := by
    refine (hUC ℝ RealFourSpace (RealFourSpace →L[ℝ] ℝ × RealFourSpace) (RealFourSpace →L[ℝ] ℝ × RealFourSpace) (RealFourSpace →L[ℝ] ℝ × RealFourSpace) l (fun _ => ball x ρ)).1 k _ _
      hd0 (Filter.Eventually.of_forall fun n y _ => ?_)
    exact ((hasFDerivAt_const n y).prodMk (hasFDerivAt_id y)).fderiv.trans (by ext <;> simp)
  have h1 := (hUB ℝ RealFourSpace (ℝ × RealFourSpace) W l (fun _ => ball x ρ) k (fun n y => (n, y))).1 (fun _ => O) (fun _ => F) hd
    (by
      rw [hl, Filter.eventually_principal]
      intro n hn
      refine ⟨(contDiff_const.prodMk contDiff_id).contDiffOn, fun y hy => ⟨⟨?_, ?_⟩, hy⟩⟩
      · linarith [hn.1]
      · linarith [hn.2]) h3
  obtain ⟨C, hC⟩ := h1
  rw [hl, Filter.eventually_principal] at hC
  exact ⟨C, fun s hs y hy j hj => (hC s hs).2.2 j (by omega) y hy⟩

theorem exists_bound_norm_inverse {F : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {U : Set RealFourSpace}
    (hF : ContinuousOn F (univ ×ˢ U)) (hinv : ∀ s, ∀ y ∈ U, (F (s, y)).IsInvertible) {x : RealFourSpace} {ρ : ℝ}
    (hρ : closedBall x ρ ⊆ U) : ∃ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x ρ, ‖(F (s, y)).inverse‖ ≤ K := by
  have hc : ContinuousOn (fun z => ‖(F z).inverse‖) (univ ×ˢ U) := by
    intro z hz
    obtain ⟨E, hE⟩ := hinv z.1 z.2 hz.2
    have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
    have hz' : F z = E := by rw [hE]
    rw [← hz'] at h0
    exact (h0.comp_continuousWithinAt (hF z hz)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x ρ)).exists_bound_of_continuousOn
    (hc.mono (prod_mono (subset_univ _) hρ))
  refine ⟨C, fun s hs y hy => ?_⟩
  have := hC (s, y) ⟨hs, hy⟩
  rwa [Real.norm_eq_abs, abs_norm] at this

theorem exists_closedBall_eventually_lt {T : ℝ × RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hT : ContinuousOn T (univ ×ˢ U))
    {t₀ c : ℝ} {x : RealFourSpace} (hx : x ∈ U) (h : T (t₀, x) < c) :
    ∃ ρ > 0, closedBall x ρ ⊆ U ∧ ∀ᶠ s in 𝓝 t₀, ∀ y ∈ closedBall x ρ, T (s, y) < c := by
  have hn : univ ×ˢ U ∈ 𝓝 (t₀, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have h1 : {z | T z < c} ∈ 𝓝 (t₀, x) := (hT.continuousAt hn).eventually (gt_mem_nhds h)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h1
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := h1
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht₂ (hU.mem_nhds hx))
  refine ⟨ε / 2, by positivity, fun y hy => (hεs (closedBall_subset_ball (by linarith) hy)).2, ?_⟩
  filter_upwards [ht₁] with s hs y hy
  exact hsub ⟨hs, (hεs (closedBall_subset_ball (by linarith) hy)).1⟩

theorem exists_closedBall_eventually_gt {T : ℝ × RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hT : ContinuousOn T (univ ×ˢ U))
    {t₀ c : ℝ} {x : RealFourSpace} (hx : x ∈ U) (h : c < T (t₀, x)) :
    ∃ ρ > 0, closedBall x ρ ⊆ U ∧ ∀ᶠ s in 𝓝 t₀, ∀ y ∈ closedBall x ρ, c < T (s, y) := by
  have := exists_closedBall_eventually_lt (T := fun z => -T z) hU hT.neg hx (c := -c) (by simpa using h)
  simpa using this

end PinnedSolutionLocalEstimates
end MonopoleEquations
