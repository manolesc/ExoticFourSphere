import MonopoleEquations.BubbleTreeModels.BubbleDensityAtomFamily
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
open BubbleTreeContinuity MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
  {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
  {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
  {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}

theorem tendsto_root_energyDensity_and_frame (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D)
    (a : Fin 𝒜.numCharts) {u0 : RealFourSpace} (hu0 : u0 ∈ 𝒜.chartTarget a) :
    Tendsto (fun w : StandardInnerSpace d × RealFourSpace => antiSelfDualEnergyDensity ((𝒟.metric (z w.1).time).frame a) ((z w.1).configuration.potential a) w.2 *
        ((𝒟.metric (z w.1).time).frame a).volumeDensity w.2) (𝓝[D] x0 ×ˢ 𝓝 u0)
      (𝓝 (antiSelfDualEnergyDensity ((𝒟.metric (z x0).time).frame a) ((z x0).configuration.potential a) u0 * ((𝒟.metric (z x0).time).frame a).volumeDensity u0)) ∧
    Tendsto (fun w : StandardInnerSpace d × RealFourSpace => (𝒟.metric (z w.1).time).frame a w.2) (𝓝[D] x0 ×ˢ 𝓝 u0)
      (𝓝 ((𝒟.metric (z x0).time).frame a u0)) := by
  have hO : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  obtain ⟨ht, -, -⟩ := tendsto_time_and_attachment_and_energy hL hx0
  obtain ⟨h1, hv, hc, hvol⟩ := frame_tendsto_of_tendsto_time (e := fun t => (𝒟.metric t).frame a) hO (𝒟.isSmoothFamily_metric a)
    (fun t u hu => ((𝒟.metric t).frame_isSmoothOn a).isInvertible u hu) ht hu0
  have hs : ∀ x ∈ D, ContDiffOn ℝ ∞ ((z x).configuration.potential a) (𝒜.chartTarget a) := fun x hx =>
    (hadm x hx).isSolution.isSmoothConfiguration.isConnection.smooth a
  obtain ⟨hA, hdA⟩ := tendsto_and_fderiv_of_iteratedFDerivTwoDistBoundedOnCompacts (hL.base_iteratedFDerivTwoDistBounded a).1 hO hx0 hu0 ((hs x0 hx0).of_le (by simp))
  have hd : ∀ᶠ w : StandardInnerSpace d × RealFourSpace in 𝓝[D] x0 ×ˢ 𝓝 u0, DifferentiableAt ℝ ((z w.1).configuration.potential a) w.2 := by
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (hO.mem_nhds hu0)] with w hw
    exact ((hs w.1 hw.1).differentiableOn (by simp) w.2 hw.2).differentiableAt (hO.mem_nhds hw.2)
  have hd0 : DifferentiableAt ℝ ((z x0).configuration.potential a) u0 :=
    ((hs x0 hx0).differentiableOn (by simp) u0 hu0).differentiableAt (hO.mem_nhds hu0)
  exact ⟨(tendsto_antiSelfDualEnergyDensity_of_tendsto_fieldStrength (tendsto_fieldStrength (e := fun w : StandardInnerSpace d × RealFourSpace => (𝒟.metric (z w.1).time).frame a)
    (A := fun w : StandardInnerSpace d × RealFourSpace => (z w.1).configuration.potential a) (u := Prod.snd) hd hd0 hv hc hA hdA)).mul hvol, h1⟩

theorem tendsto_point_of_parent_eq_none (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D)
    (c : Fin n) (hc : par c = none) : Tendsto (fun x => pt x c) (𝓝[D] x0) (𝓝 (pt x0 c)) := by
  obtain ⟨-, hatt, -⟩ := tendsto_time_and_attachment_and_energy hL hx0
  have e : ∀ x ∈ D, pt x c = (𝒜.chart (ch c)).symm (att x c) := fun x hx => by
    obtain ⟨h1, h2⟩ := (hadm x hx).basePoint_mem_chart_source c
    have h2 := h2 hc
    simp only [treeAt] at h1 h2
    rw [h2, (𝒜.chart (ch c)).left_inv h1]
  have hm : att x0 c ∈ (𝒜.chart (ch c)).target := by
    obtain ⟨h1, h2⟩ := (hadm x0 hx0).basePoint_mem_chart_source c
    have h2 := h2 hc
    simp only [treeAt] at h1 h2
    rw [h2]; exact (𝒜.chart (ch c)).map_source h1
  rw [e x0 hx0]
  exact (((𝒜.chart (ch c)).continuousAt_symm hm).tendsto.comp (hatt c)).congr'
    (eventually_mem_nhdsWithin.mono fun x hx => (e x hx).symm)

theorem ite_mul_mul_eq {A A' : Prop} [Decidable A] [Decidable A'] (h : A ↔ A') (m q φ : ℝ) :
    (if A then m * (q * φ) else 0) = (if A' then m * q else 0) * φ := by
  by_cases ha : A
  · rw [if_pos ha, if_pos (h.1 ha)]; ring
  · rw [if_neg ha, if_neg (fun h' => ha (h.2 h'))]; ring

theorem isCompact_tsupport_outerCutoff (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : IsCompact (tsupport (C.outerCutoff a)) := (C.hasCompactSupport_outerCutoff a).1.isCompact

open Classical in
theorem isDensityAtomFamily_root [T2Space X] (C : ChartCutoffs 𝒜) (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D)
    (a : Fin 𝒜.numCharts) :
    IsDensityAtomFamily (𝓝[D] x0) n (fun x => ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).energyFunctional)
      (fun x u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u)
      (fun x c => if par c = none ∧ pt x c ∈ (𝒜.chart a).source then
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * C.outerCutoff a (𝒜.chart a (pt x c)) else 0)
      (fun x c => 𝒜.chart a (pt x c)) := by
  set K := tsupport (C.outerCutoff a) with hKd
  have hK : IsCompact K := isCompact_tsupport_outerCutoff C a
  have hKU : K ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2
  obtain ⟨-, -, hmass⟩ := tendsto_time_and_attachment_and_energy hL hx0
  obtain ⟨CG, hCG⟩ := exists_eventually_le_of_tendsto_prod_nhds hK (F := fun x u => antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u *
      ((𝒟.metric (z x).time).frame a).volumeDensity u) (fun u hu => (tendsto_root_energyDensity_and_frame hL hadm hx0 a (hKU hu)).1)
    (F0 := fun u => antiSelfDualEnergyDensity ((𝒟.metric (z x0).time).frame a) ((z x0).configuration.potential a) u * ((𝒟.metric (z x0).time).frame a).volumeDensity u) (by
      have he := (𝒟.metric (z x0).time).frame_isSmoothOn a
      have hA : ContDiffOn ℝ ∞ ((z x0).configuration.potential a) (𝒜.chartTarget a) := (hadm x0 hx0).isSolution.isSmoothConfiguration.isConnection.smooth a
      refine (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (contDiffOn_fieldStrength he hA).continuousOn).norm.pow 2 |>.mul
        he.contDiffOn_volumeDensity.continuousOn).mono hKU)
  have hG0 : ∀ x u, 0 ≤ antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u :=
    fun x u => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (abs_nonneg _))
  have hf0 : ∀ x u, 0 ≤ C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u :=
    fun x u => by rw [mul_assoc]; exact mul_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1 (hG0 x u)
  have hfK : ∀ x, ∀ u ∉ K, C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u = 0 :=
    fun x u hu => by rw [image_eq_zero_of_notMem_tsupport hu]; ring
  have hfb : ∀ᶠ x in 𝓝[D] x0, ∀ u,
      C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u ≤ max CG 0 := by
    filter_upwards [hCG] with x hx u
    by_cases hu : u ∈ K
    · rw [mul_assoc]
      calc _ ≤ 1 * (antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u) :=
            mul_le_mul_of_nonneg_right (C.cutoffs_nonneg_le_one a u).2.2.2 (hG0 x u)
        _ ≤ _ := by rw [one_mul]; exact (hx u hu).trans (le_max_left _ _)
    · rw [hfK x u hu]; exact le_max_right _ _
  have hreg : ∀ x ∈ D, Continuous (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u *
      ((𝒟.metric (z x).time).frame a).volumeDensity u) ∧ Integrable (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u *
      ((𝒟.metric (z x).time).frame a).volumeDensity u) := fun x hx => by
    have he := (𝒟.metric (z x).time).frame_isSmoothOn a
    have hA : ContDiffOn ℝ ∞ ((z x).configuration.potential a) (𝒜.chartTarget a) := (hadm x hx).isSolution.isSmoothConfiguration.isConnection.smooth a
    have hc : Continuous (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u *
        ((𝒟.metric (z x).time).frame a).volumeDensity u) := continuous_iff_continuousAt.2 fun u => by
      simp only [mul_assoc]
      refine continuousAt_comp_smul_of_mem_tsupport (C.contDiff_innerCutoff_outerCutoff a).2.continuous continuousAt_id fun hu => ?_
      have hu := he.isOpen.mem_nhds ((C.hasCompactSupport_outerCutoff a).2 hu)
      exact (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.continuousAt.comp
        ((contDiffOn_fieldStrength he hA).continuousOn.continuousAt hu)).norm.pow 2).mul (he.contDiffOn_volumeDensity.continuousOn.continuousAt hu)
    have hk : HasCompactSupport (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u *
        ((𝒟.metric (z x).time).frame a).volumeDensity u) := (C.hasCompactSupport_outerCutoff a).1.mul_right.mul_right
    exact ⟨hc, hc.integrable_of_hasCompactSupport hk⟩
  have hm0 : ∀ x c, 0 ≤ (if par c = none ∧ pt x c ∈ (𝒜.chart a).source then
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * C.outerCutoff a (𝒜.chart a (pt x c)) else 0) := fun x c => by
    split_ifs
    exacts [mul_nonneg (subtreeEnergy_nonneg (T := treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) c) (C.cutoffs_nonneg_le_one a _).2.2.1, le_rfl]
  set Q := (𝒜.chart a).symm '' K with hQd
  have hQc : IsCompact Q := hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
  have hQs : Q ⊆ (𝒜.chart a).source := by
    rintro _ ⟨u, hu, rfl⟩; exact (𝒜.chart a).map_target (hKU hu)
  have hmQ : ∀ x c, (if par c = none ∧ pt x c ∈ (𝒜.chart a).source then
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * C.outerCutoff a (𝒜.chart a (pt x c)) else 0) ≠ 0 →
      par c = none ∧ pt x c ∈ Q ∧ 𝒜.chart a (pt x c) ∈ K := fun x c h => by
    by_cases hc : par c = none ∧ pt x c ∈ (𝒜.chart a).source
    · rw [if_pos hc] at h
      have h2 : 𝒜.chart a (pt x c) ∈ K := subset_tsupport _ (right_ne_zero_of_mul h)
      exact ⟨hc.1, ⟨_, h2, (𝒜.chart a).left_inv hc.2⟩, h2⟩
    · exact absurd (if_neg hc) h
  have hoff : ∀ c, par c = none → pt x0 c ∉ Q → ∀ᶠ x in 𝓝[D] x0,
      (if par c = none ∧ pt x c ∈ (𝒜.chart a).source then
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * C.outerCutoff a (𝒜.chart a (pt x c)) else 0) = 0 :=
    fun c hc hq => by
      filter_upwards [(tendsto_point_of_parent_eq_none hL hadm hx0 c hc).eventually (hQc.isClosed.isOpen_compl.mem_nhds hq)] with x hx
      by_contra h
      exact hx (hmQ x c h).2.1
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ⟨(hreg x hx).1, (hreg x hx).2, hf0 x, hm0 x, fun φ _ => ?_⟩
    simp only [BubbleTree.localModel, treeAt]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact ite_mul_mul_eq Iff.rfl _ _ _
  · refine ⟨max CG 0 * (volume : Measure RealFourSpace).real K +
      ((∑ c, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x0).descendantEnergy c) + 1), ?_⟩
    filter_upwards [hfb, eventually_le_add_one_of_tendsto (tendsto_finsetSum Finset.univ fun c _ => tendsto_subtreeEnergy_of_tendsto_energy (p := p) (k := k) (B₀ := B₀) (par := par)
      (ch := ch) (z := z) (pt := pt) (att := att) (χ0 := χ0) (χv := χv) hmass c), self_mem_nhdsWithin]
      with x h1 h2 hx
    have i1 : (∫ u, C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u) ≤
        max CG 0 * (volume : Measure RealFourSpace).real K := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (hfK x)]
      calc _ ≤ ∫ u in K, max CG 0 := setIntegral_mono_on (hreg x hx).2.integrableOn
            (integrableOn_const (C := max CG 0) (μ := (volume : Measure RealFourSpace)) (s := K) hK.measure_lt_top.ne)
            (isClosed_tsupport _).measurableSet
            fun u _ => h1 u
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have i2 : (∑ c, if par c = none ∧ pt x c ∈ (𝒜.chart a).source then
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * C.outerCutoff a (𝒜.chart a (pt x c)) else 0) ≤
        ∑ c, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c := Finset.sum_le_sum fun c _ => by
      have := subtreeEnergy_nonneg (T := treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) c
      split_ifs
      · exact mul_le_of_le_one_right this (C.cutoffs_nonneg_le_one a _).2.2.2
      · exact this
    exact add_le_add i1 (i2.trans h2)
  · have HJ : ∀ j : Fin n × Fin n, ∃ sp > 0, ∀ᶠ x in 𝓝[D] x0,
        (if par j.1 = none ∧ pt x j.1 ∈ (𝒜.chart a).source then
          (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy j.1 * C.outerCutoff a (𝒜.chart a (pt x j.1)) else 0) ≠ 0 →
        (if par j.2 = none ∧ pt x j.2 ∈ (𝒜.chart a).source then
          (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy j.2 * C.outerCutoff a (𝒜.chart a (pt x j.2)) else 0) ≠ 0 →
        𝒜.chart a (pt x j.1) ≠ 𝒜.chart a (pt x j.2) → sp ≤ dist (𝒜.chart a (pt x j.1)) (𝒜.chart a (pt x j.2)) := by
      rintro ⟨c, c'⟩
      by_cases h : par c = none ∧ par c' = none ∧ c ≠ c' ∧ pt x0 c ∈ Q ∧ pt x0 c' ∈ Q
      · obtain ⟨h1, h2, hne, hq1, hq2⟩ := h
        have hp : pt x0 c ≠ pt x0 c' := by
          have := ((hadm x0 hx0).siblings_separated c c' hne (h1.trans h2.symm)).1 (by simpa [treeAt] using h1)
          simpa [treeAt] using this
        have hd : 𝒜.chart a (pt x0 c) ≠ 𝒜.chart a (pt x0 c') := fun e => hp ((𝒜.chart a).injOn (hQs hq1) (hQs hq2) e)
        have hpos : 0 < dist (𝒜.chart a (pt x0 c)) (𝒜.chart a (pt x0 c')) := dist_pos.2 hd
        refine ⟨_, half_pos hpos, ?_⟩
        have t1 := ((𝒜.chart a).continuousAt (hQs hq1)).tendsto.comp (tendsto_point_of_parent_eq_none hL hadm hx0 c h1)
        have t2 := ((𝒜.chart a).continuousAt (hQs hq2)).tendsto.comp (tendsto_point_of_parent_eq_none hL hadm hx0 c' h2)
        filter_upwards [(t1.dist t2).eventually (lt_mem_nhds (half_lt_self hpos))] with x hx _ _ _
        exact hx.le
      · refine ⟨1, one_pos, ?_⟩
        by_cases h1 : par c = none
        swap
        · exact Eventually.of_forall fun x hm => absurd (hmQ x c hm).1 h1
        by_cases h2 : par c' = none
        swap
        · exact Eventually.of_forall fun x _ hm => absurd (hmQ x c' hm).1 h2
        by_cases hne : c = c'
        · exact Eventually.of_forall fun x _ _ he => absurd (by rw [hne]) he
        by_cases hq1 : pt x0 c ∈ Q
        · have hq2 : pt x0 c' ∉ Q := fun hq2 => h ⟨h1, h2, hne, hq1, hq2⟩
          exact (hoff c' h2 hq2).mono fun x hx _ hm => absurd hx hm
        · exact (hoff c h1 hq1).mono fun x hx hm => absurd hx hm
    obtain ⟨sp, hsp, H⟩ := exists_pos_forall_of_finite_of_antitone (fun j a b _ hab (h : ∀ᶠ x in 𝓝[D] x0, _) =>
      h.mono fun x hx h1 h2 h3 => hab.trans (hx h1 h2 h3)) HJ
    refine ⟨sp, hsp, ?_⟩
    filter_upwards [eventually_all.2 H] with x hx c c'
    exact hx (c, c')
  · exact ⟨RK, Eventually.of_forall fun x c hm => mem_closedBall_zero_iff.1 (hRK (hmQ x c hm).2.2)⟩
  · exact fun ρ => ⟨max CG 0, hfb.mono fun x hx u _ => hx u⟩
  · refine fun η hη => ⟨RK, Eventually.of_forall fun x => ?_⟩
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun u hu => hfK x u (fun huK => (mem_compl_iff _ _).1 hu (hRK huK)))]
    exact hη.le

end DensityAtomFamilyConvergence
end MonopoleEquations
