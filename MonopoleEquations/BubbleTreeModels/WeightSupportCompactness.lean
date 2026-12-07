import MonopoleEquations.BubbleTreeModels.RootDensityAtomFamily
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open BubbleTreeContinuity MomentDistControlledDependence DensityAtomFamilyConvergence

theorem weightSupportLocallyUniformlyCompact [Fact TwoChartConnectionProperties] [Fact LeftRightMulIsDoubleCover] [Fact ExistsInvariantMeasuresAndCutoffs] : WeightSupportLocallyUniformlyCompact := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hL hadm
    x₀ hx₀ σ hσ as
  have hN : 0 < σ.bound := one_pos.trans_le hσ.1
  have hδ : 0 < σ.bound⁻¹ := inv_pos.2 hN
  have node : ∀ i : Fin σ.numNodes, ∃ l0 > 0, ∃ R : ℝ, ∀ᶠ x in 𝓝[D] x₀, ∀ θ : σ.ParameterSpace r s,
      (∀ i, 0 < (θ.2 i).2.1) → (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
        ‖(θ.2 i).1‖ ≤ R ∧ l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ R := by
    intro i
    have hsp : ∀ x (θ : σ.ParameterSpace r s), (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
        σ.bound⁻¹ ≤ ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread
          (θ.2 i).1 (θ.2 i).2.1 := fun x θ hw => by
      rw [inv_le_iff_one_le_mul₀' hN]; exact ((conditions_of_weightDensity_ne_zero hw).2.2 i).2.1.le
    have hρU : tsupport (C.innerCutoff (σ.chartIndex i)) ⊆ 𝒜.chartTarget (σ.chartIndex i) := (tsupport_innerCutoff_subset_outerCutoff C _).trans (C.hasCompactSupport_outerCutoff _).2
    cases hi : as i with
    | none =>
      obtain ⟨Dd, hDd⟩ := exists_eventually_le_of_tendsto_prod_nhds (isCompact_tsupport_innerCutoff C (σ.chartIndex i))
        (F := fun x y => ‖(𝒟.metric (z x).time).frame (σ.chartIndex i) y‖)
        (fun y hy => (tendsto_root_energyDensity_and_frame hL hadm hx₀ (σ.chartIndex i) (hρU hy)).2.norm)
        ((((𝒟.metric (z x₀).time).frame_isSmoothOn (σ.chartIndex i)).contDiffOn.continuousOn.norm).mono hρU)
      obtain ⟨l0, hl0, H⟩ := (isDensityAtomFamily_root C hL hadm hx₀ (σ.chartIndex i)).exists_pos_le_scale_of_le_energySpread (r := r) (s := s) (V := V) (k := k)
        σ.bound⁻¹ (max Dd 0) hδ (le_max_right _ _)
      obtain ⟨Rρ, hRρ⟩ := (isCompact_tsupport_innerCutoff C (σ.chartIndex i)).isBounded.subset_closedBall 0
      refine ⟨l0, hl0, max Rρ 1, ?_⟩
      filter_upwards [H, hDd] with x hx hD θ hθ hw
      have h1 := ((conditions_of_weightDensity_ne_zero hw).2.2 i).1
      rw [hi] at h1
      have hy : (θ.2 i).1 ∈ tsupport (C.innerCutoff (σ.chartIndex i)) := subset_tsupport _ h1
      have hs := hsp x θ hw
      rw [hi] at hs
      exact ⟨le_max_of_le_left (mem_closedBall_zero_iff.1 (hRρ hy)),
        hx _ (fun φ _ => rfl) _ _ (hθ i) (((𝒟.metric _).frame_isSmoothOn (σ.chartIndex i)).isInvertible _ (hρU hy))
          ((hD _ hy).trans (le_max_left _ _)) hs, le_max_of_le_right (scale_le_one_of_root_of_weightDensity_ne_zero hσ hθ hw i hi)⟩
    | some v =>
      obtain ⟨l0, hl0, H1⟩ := (isDensityAtomFamily_bubble hS.isAdmissible hL hadm hx₀ v).exists_pos_le_scale_of_le_energySpread (r := r) (s := s) (V := V) (k := k)
        σ.bound⁻¹ 1 hδ zero_le_one
      obtain ⟨R, H2⟩ := (isDensityAtomFamily_bubble hS.isAdmissible hL hadm hx₀ v).exists_norm_le_and_scale_le_of_le_energySpread (r := r) (s := s) (V := V) (k := k) σ.bound⁻¹ hδ
      refine ⟨l0, hl0, R, ?_⟩
      filter_upwards [H1, H2, self_mem_nhdsWithin] with x h1 h2 hxD θ hθ hw
      have hr := ((conditions_of_weightDensity_ne_zero hw).2.2 i).1
      rw [hi] at hr
      have hv : pt x v ∈ (𝒜.chart (σ.chartIndex i)).source := by
        by_contra hv
        exact hr (if_neg hv)
      have hf := norm_localModel_frame_apply_vertex C (hadm x hxD) hv
      have hinv : ∀ y, (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (some v)).frame y).IsInvertible :=
        fun y => isInvertible_of_norm_map_eq (hf y)
      have hiso : ∀ y w, ‖(((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (some v)).frame y).inverse w‖
          = ‖w‖ := fun y w => by rw [← hf y, (hinv y).self_apply_inverse]
      have hs := hsp x θ hw
      rw [hi] at hs
      obtain ⟨hb1, hb2⟩ := h2 _ (fun φ _ => rfl) hiso _ _ (hθ i) hs
      exact ⟨hb1, h1 _ (fun φ _ => rfl) _ _ (hθ i) (hinv _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [hf, one_mul]) hs, hb2⟩
  choose l0 hl0 R hR using node
  have hG : ∀ r s, IsCompact (univ : Set (GaugeGroup r s)) := fun r s => by
    haveI := ((Fact.out : ExistsInvariantMeasuresAndCutoffs).1 r s).2.1
    exact isCompact_univ
  refine ⟨_, eventually_all.2 hR, (univ.pi fun a => (tsupport (C.innerCutoff a) ∪ closedBall 0 2) ×ˢ univ) ×ˢ
    (univ.pi fun i => closedBall 0 (R i) ×ˢ Icc (l0 i) (R i) ×ˢ univ ×ˢ univ),
    (isCompact_univ_pi fun a => ((isCompact_tsupport_innerCutoff C a).union (isCompact_closedBall _ _)).prod (hG _ _)).prod
      (isCompact_univ_pi fun i => (isCompact_closedBall _ _).prod (isCompact_Icc.prod ((hG _ _).prod (hG _ _)))),
    fun θ hθ i => (hl0 i).trans_le (hθ.2 i trivial).2.1.1, fun x hx θ hθ hw => ⟨fun a _ => ⟨?_, trivial⟩,
      fun i _ => ⟨mem_closedBall_zero_iff.2 (hx i θ hθ hw).1, (hx i θ hθ hw).2, trivial, trivial⟩⟩⟩
  by_cases hU : (𝒜.chartTarget a).Nonempty
  · exact .inl (subset_tsupport _ (((conditions_of_weightDensity_ne_zero hw).2.1 a).1 hU))
  · exact .inr (mem_closedBall_zero_iff.2 (((conditions_of_weightDensity_ne_zero hw).2.1 a).2 hU).le)

instance instFactWeightSupportLocallyUniformlyCompact [Fact TwoChartConnectionProperties] [Fact LeftRightMulIsDoubleCover] [Fact ExistsInvariantMeasuresAndCutoffs] :
    Fact WeightSupportLocallyUniformlyCompact := ⟨weightSupportLocallyUniformlyCompact⟩

end MonopoleEquations
