import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrbitZeroSetTopology
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem mem_zeroSet_of_toOrbitSpace_eq [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) {w z : ℝ × X} (hw : w ∈ 𝒢.zeroSet)
    (h : 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace w) : z ∈ 𝒢.zeroSet := by
  obtain ⟨h1, g, h2⟩ := (((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.1 w z).1 h.symm
  have hz : z = (w.1, 𝒢.action w.1 g w.2) := Prod.ext h1 h2
  subst hz
  refine ⟨hV.act_mem_domain _ _ _ hw.1, ?_⟩
  show 𝒢.fieldEquation w.1 (𝒢.action w.1 g w.2) = 0
  rw [hV.equation_act _ _ _ hw.1, hw.2, map_zero]

theorem t2Space_orbitZeroSet [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) : T2Space 𝒢.orbitZeroSet := by
  have := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.2.1
  have hsub : ∀ q : 𝒢.orbitZeroSet, (q : 𝒢.OrbitSpace) ∈ 𝒢.toOrbitSpace '' 𝒢.domain := by
    rintro ⟨_, z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩
  exact T2Space.of_injective_continuous (f := fun q : 𝒢.orbitZeroSet => (⟨q.1, hsub q⟩ : 𝒢.toOrbitSpace '' 𝒢.domain))
    (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')) (continuous_subtype_val.subtype_mk _)

theorem weaklyLocallyCompactSpace_orbitZeroSet [Fact OrbitMapOpenSeparated] [Fact ExistsLiftedChartInSlice] (hV : 𝒢.IsAdmissible)
    (hreg : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) : WeaklyLocallyCompactSpace 𝒢.orbitZeroSet := by
  have hQ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV
  refine ⟨fun q => ?_⟩
  obtain ⟨z, hz, hqz⟩ := q.2
  have h0 := ((Fact.out : ExistsLiftedChartInSlice) X Y L L' G 𝒢 hV 0 z hz (hreg z hz)).1.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, index (𝒢.deformationOperator z.1 z.2) = n := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hC := (Fact.out : ExistsLiftedChartInSlice) X Y L L' G 𝒢 hV n z hz (hreg z hz)
  obtain ⟨v₀, hv₀, hδ⟩ := hC.1.2 hn
  obtain ⟨V, ψ, hch, h0V, hψ0, -, -⟩ := hC.2 v₀ hv₀ hδ univ univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hch.isOpen _ h0V
  let f := fun v : ℝ × RealCoordinateSpace n => 𝒢.toOrbitSpace (v.1, ψ v)
  have hfc : ContinuousOn f V :=
    hQ.2.1.comp_continuousOn (continuousOn_fst.prodMk hch.contDiffOn.continuousOn)
  have hKV : Metric.closedBall ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (f '' Metric.closedBall ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hfc.mono hKV)
  have hKZ : f '' Metric.closedBall ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2) ⊆ 𝒢.orbitZeroSet := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨_, hch.mem_zeroSet v (hKV hv), rfl⟩
  obtain ⟨O', hO', hOeq⟩ := hch.exists_isOpen_image_eq_inter (Metric.ball ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2))
    ((Metric.ball_subset_ball (by linarith)).trans hball) Metric.isOpen_ball
  have hOeq' : f '' Metric.ball ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2) = O' ∩ 𝒢.orbitZeroSet := hOeq
  refine ⟨Subtype.val ⁻¹' (f '' Metric.closedBall ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2)), ?_, ?_⟩
  · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hKZ]
    exact hK
  · refine mem_of_superset ((hO'.preimage continuous_subtype_val).mem_nhds ?_) ?_
    · have : (q : 𝒢.OrbitSpace) ∈ f '' Metric.ball ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2) := by
        refine ⟨(z.1, 0), Metric.mem_ball_self (by linarith), ?_⟩
        show 𝒢.toOrbitSpace (z.1, ψ (z.1, 0)) = q
        rw [hψ0]; exact hqz
      rw [hOeq'] at this; exact this.1
    · intro p hp
      have : (p : 𝒢.OrbitSpace) ∈ f '' Metric.ball ((z.1, 0) : ℝ × RealCoordinateSpace n) (ε / 2) := by
        rw [hOeq']; exact ⟨hp, p.2⟩
      exact image_mono Metric.ball_subset_closedBall this

theorem isCompact_closure_of_forall_seq_lift_tendsto [Fact OrbitMapOpenSeparated] (hV : 𝒢.IsAdmissible) [TopologicalSpace.MetrizableSpace 𝒢.orbitZeroSet] (A : Set 𝒢.orbitZeroSet)
    (hA : ∀ y : ℕ → 𝒢.orbitZeroSet, (∀ n, y n ∈ A) → ∃ (φ : ℕ → ℕ) (z : ℕ → ℝ × X) (z₀ : ℝ × X),
      StrictMono φ ∧ (∀ n, (y (φ n)).1 = 𝒢.toOrbitSpace (z n)) ∧ z₀ ∈ 𝒢.domain ∧ Tendsto z atTop (𝓝 z₀)) :
    IsCompact (closure A) := by
  have hQ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV
  let _ : MetricSpace 𝒢.orbitZeroSet := TopologicalSpace.metrizableSpaceMetric _
  have lim : ∀ y : ℕ → 𝒢.orbitZeroSet, (∀ n, y n ∈ A) →
      ∃ q : 𝒢.orbitZeroSet, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 q) := by
    intro y hy
    obtain ⟨φ, z, z₀, hφ, hyz, hz₀, hzt⟩ := hA y hy
    have hzZ : ∀ n, z n ∈ 𝒢.zeroSet := fun n => by
      obtain ⟨w, hw, hwq⟩ := (y (φ n)).2
      exact mem_zeroSet_of_toOrbitSpace_eq 𝒢 hV hw ((hyz n).symm.trans hwq.symm)
    have hF : 𝒢.fieldEquation z₀.1 z₀.2 = 0 := by
      have hc : ContinuousWithinAt (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) 𝒢.domain z₀ :=
        hV.contDiffOn_equation.continuousOn z₀ hz₀
      have h1 := hc.tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall fun n => (hzZ n).1⟩)
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (hzZ n).2.symm)
    refine ⟨⟨𝒢.toOrbitSpace z₀, z₀, ⟨hz₀, hF⟩, rfl⟩, φ, hφ, ?_⟩
    rw [tendsto_subtype_rng]
    exact ((hQ.2.1.tendsto z₀).comp hzt).congr fun n => (hyz n).symm
  refine IsSeqCompact.isCompact fun x hx => ?_
  have hex : ∀ n : ℕ, ∃ a ∈ A, dist (x n) a < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.1 (hx n) _ Nat.one_div_pos_of_nat
  choose a ha had using hex
  obtain ⟨q, φ, hφ, hq⟩ := lim a ha
  refine ⟨q, mem_closure_of_tendsto hq (Eventually.of_forall fun n => ha (φ n)), φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hq ⊢
  have h1 : Tendsto (fun n => dist (x (φ n)) (a (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (had (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (a (φ n)) q) ?_
  simpa using h1.add hq

end OrbitZeroSetTopology

theorem orbitZeroSetCompactnessCriterion [Fact OrbitMapOpenSeparated] [Fact ExistsLiftedChartInSlice] : OrbitZeroSetCompactnessCriterion := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV hX hreg
  have hQ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV
  have : SecondCountableTopology 𝒢.OrbitSpace := hQ.2.2.2.2.1 hX
  have := OrbitZeroSetTopology.t2Space_orbitZeroSet 𝒢 hV
  have := OrbitZeroSetTopology.weaklyLocallyCompactSpace_orbitZeroSet 𝒢 hV hreg
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun A hA => OrbitZeroSetTopology.isCompact_closure_of_forall_seq_lift_tendsto 𝒢 hV A hA⟩

instance instFactOrbitZeroSetCompactnessCriterion [Fact OrbitMapOpenSeparated] [Fact ExistsLiftedChartInSlice] : Fact OrbitZeroSetCompactnessCriterion :=
  ⟨orbitZeroSetCompactnessCriterion⟩

end MonopoleEquations
