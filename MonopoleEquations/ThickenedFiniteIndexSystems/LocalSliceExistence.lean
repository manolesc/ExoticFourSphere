import MonopoleEquations.ThickenedFiniteIndexSystems.SliceMapLocalHomeomorph
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSliceExistence
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem exists_nhds_actsTrivially_of_injOn_sliceMap (h : 𝒢.IsAdmissible) (z₀ : ℝ × X) (hz : z₀ ∈ 𝒢.domain) (S : Set (L × ℝ × X))
    (hS : S ∈ 𝓝 (0, z₀)) (hi : InjOn (sliceMap 𝒢 z₀) S) :
    ∃ W ∈ 𝓝 z₀, ∀ t x g, (t, x) ∈ W → (t, 𝒢.action t g x) ∈ W → 𝒢.gaugeFixing z₀.1 z₀.2 (x - z₀.2) = 0 →
      𝒢.gaugeFixing z₀.1 z₀.2 (𝒢.action t g x - z₀.2) = 0 → 𝒢.ActsTrivially g := by
  by_contra hc
  push Not at hc
  obtain ⟨U, hU⟩ := (𝓝 z₀).exists_antitone_basis
  choose t x g h1 h2 h3 h4 h5 using fun n => hc (U n) (hU.mem n)
  have T1 : Tendsto (fun n => (t n, x n)) atTop (𝓝 z₀) := hU.tendsto h1
  have T2 : Tendsto (fun n => (t n, 𝒢.action (t n) (g n) (x n))) atTop (𝓝 z₀) := hU.tendsto h2
  obtain ⟨φ, g₀, ξ, hφ, hξ, hg⟩ := h.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => (t n, x n)) g z₀ z₀.2 hz T1
    ((continuous_snd.tendsto _).comp T2)
  have T1' := T1.comp hφ.tendsto_atTop
  have T2' := T2.comp hφ.tendsto_atTop
  have T3 : Tendsto (fun n => (ξ n, t (φ n), x (φ n))) atTop (𝓝 (0, z₀)) := hξ.prodMk_nhds T1'
  have htend : Tendsto (fun n => ((0 : L), t (φ n), 𝒢.action (t (φ n)) (g (φ n)) (x (φ n)))) atTop
      (𝓝 (0, z₀)) := tendsto_const_nhds.prodMk_nhds T2'
  have hcont : Continuous fun z : L × ℝ × X => 𝒢.action z.2.1 g₀ (𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) :=
    (continuous_action h g₀).comp ((continuous_fst.comp continuous_snd).prodMk h.contDiff_act_exp.continuous)
  have T5 := (hcont.tendsto _).comp T3
  have T6 := (continuous_snd.tendsto _).comp T2'
  have hfix : 𝒢.action z₀.1 g₀ z₀.2 = z₀.2 := by
    have := tendsto_nhds_unique T5 (T6.congr fun n => by
      simp only [Function.comp, hg n, h.act_mul])
    simpa only [action_expMap_zero h] using this
  have htr := (h.actsTrivially_of_act_eq_self _ _ _ hz hfix).1
  obtain ⟨n, hn1, hn2, hn3⟩ := ((T3.eventually_mem hS).and ((htend.eventually_mem hS).and
    (T1'.eventually_mem (h.isOpen_domain.mem_nhds hz)))).exists
  have key := hi hn1 hn2 (by
    simp only [sliceMap, h3, h4, action_expMap_zero h]
    rw [hg n, h.act_mul, htr])
  exact h5 (φ n) (h.actsTrivially_of_act_eq_self _ _ _ hn3 (congrArg (fun z => z.2.2) key).symm)

theorem exists_isLocalSlice_subset (h : 𝒢.IsAdmissible) (z₀ : ℝ × X) (hz : z₀ ∈ 𝒢.domain) (N₀ : Set (ℝ × X)) (hN : N₀ ∈ 𝓝 z₀) :
    ∃ N ξ s, N ⊆ N₀ ∧ 𝒢.IsLocalSlice z₀ N ξ s := by
  obtain ⟨Φ, hΦ, ha, hsm⟩ := exists_openPartialHomeomorph_sliceMap h z₀ hz
  have hS := Φ.open_source.mem_nhds ha
  obtain ⟨W₁, hW₁, hu⟩ := exists_nhds_actsTrivially_of_injOn_sliceMap h z₀ hz _ hS (hΦ ▸ Φ.injOn)
  have hP0 : ∀ z : ℝ × X, 𝒢.gaugeFixing z₀.1 z₀.2 (z.2 - z₀.2) = 0 → Φ (0, z) = (z, 0) := by
    intro z hz'
    rw [hΦ]; simp only [sliceMap, action_expMap_zero h, hz']
  have hT : (z₀, (0 : L')) ∈ Φ.target := by
    rw [← hP0 z₀ (by simp)]; exact Φ.map_source ha
  have e1 : ∀ᶠ z in 𝓝 z₀, ((0 : L), z) ∈ Φ.source :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hS
  have e2 : ∀ᶠ z in 𝓝 z₀, (z, (0 : L')) ∈ Φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hT)
  have e3 : ∀ᶠ z in 𝓝 z₀, z ∈ N₀ := hN
  have e4 : ∀ᶠ z in 𝓝 z₀, z ∈ 𝒢.domain := h.isOpen_domain.mem_nhds hz
  have e5 : ∀ᶠ z in 𝓝 z₀, z ∈ W₁ := hW₁
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (eventually_isInvertible_segment_gaugeFixing_comp_infinitesimalAction h z₀ hz))))))
  set p : ℝ × X → L × ℝ × X := fun z => Φ.symm (z, 0) with hp
  have hps : ContDiffOn ℝ ∞ p W :=
    hsm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz' => (hW z hz').2.1
  have hfix : ∀ z ∈ W, 𝒢.gaugeFixing z₀.1 z₀.2 (z.2 - z₀.2) = 0 → p z = (0, z) := by
    intro z hz' h0
    simp only [hp]
    rw [← hP0 z h0]; exact Φ.left_inv (hW z hz').1
  have hr : ∀ z ∈ W, 𝒢.gaugeFixing z₀.1 z₀.2 ((p z).2.2 - z₀.2) = 0 ∧
      𝒢.action z.1 (𝒢.expMap (p z).1) (p z).2.2 = z.2 := by
    intro z hz'
    have := Φ.right_inv (hW z hz').2.1
    rw [hΦ] at this
    have a1 : (p z).2.1 = z.1 := congrArg (fun w => w.1.1) this
    have a2 : 𝒢.action (p z).2.1 (𝒢.expMap (p z).1) (p z).2.2 = z.2 := congrArg (fun w => w.1.2) this
    exact ⟨congrArg Prod.snd this, a1 ▸ a2⟩
  refine ⟨W ∩ (fun z => (z.1, (p z).2.2)) ⁻¹' W, fun z => (p z).1, fun z => (p z).2.2,
    fun z hz' => (hW z hz'.1).2.2.1, ?_, ⟨hW0, ?_⟩, fun z hz' => (hW z hz'.1).2.2.2.1,
    hps.fst.mono inter_subset_left, hps.snd.snd.mono inter_subset_left, ?_, ?_, ?_,
    fun z hz' => (hW z hz'.1).2.2.2.2.2⟩
  · exact (continuousOn_fst.prodMk hps.snd.snd.continuousOn).isOpen_inter_preimage hWo hWo
  · show (z₀.1, (p z₀).2.2) ∈ W
    rw [hfix z₀ hW0 (by simp)]; exact hW0
  · intro z hz'
    refine ⟨⟨hz'.2, ?_⟩, hr z hz'.1⟩
    show (z.1, (p (z.1, (p z).2.2)).2.2) ∈ W
    rw [hfix _ hz'.2 (hr z hz'.1).1]; exact hz'.2
  · intro z hz' h0
    simp only [hfix z hz'.1 h0, and_self]
  · intro t x g h1 h2
    exact hu t x g (hW _ h1.1).2.2.2.2.1 (hW _ h2.1).2.2.2.2.1

end LocalSliceExistence

theorem hasLocalSlices_holds : HasLocalSlices := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h z₀ hz N₀ hN =>
  LocalSliceExistence.exists_isLocalSlice_subset h z₀ hz N₀ hN

instance instFactHasLocalSlices : Fact HasLocalSlices := ⟨hasLocalSlices_holds⟩

end MonopoleEquations
