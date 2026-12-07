import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentTransportContinuity

theorem exists_mem_segment_dist_le_max {a b a' b' w' : RealFourSpace} (hw : w' ∈ segment ℝ a' b') :
    ∃ w ∈ segment ℝ a b, dist w' w ≤ max (dist a' a) (dist b' b) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hw
  refine ⟨α • a + β • b, ⟨α, β, hα, hβ, hab, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have : α • a' + β • b' - (α • a + β • b) = α • (a' - a) + β • (b' - b) := by
    simp only [smul_sub]; abel
  rw [this]
  calc ‖α • (a' - a) + β • (b' - b)‖ ≤ ‖α • (a' - a)‖ + ‖β • (b' - b)‖ := norm_add_le _ _
    _ = α * dist a' a + β * dist b' b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, dist_eq_norm,
          dist_eq_norm]
    _ ≤ α * max (dist a' a) (dist b' b) + β * max (dist a' a) (dist b' b) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (dist a' a) (dist b' b) := by rw [← add_mul, hab, one_mul]

theorem isCompact_segment (a b : RealFourSpace) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem isOpen_setOf_notMem_segment (f : RealFourSpace) : IsOpen {w : RealFourSpace × RealFourSpace | f ∉ segment ℝ w.1 w.2} := by
  rw [Metric.isOpen_iff]
  rintro ⟨a, b⟩ hw
  simp only [mem_ofPred_eq] at hw
  have hK := isCompact_segment a b
  have hpos : 0 < infDist f (segment ℝ a b) :=
    (hK.isClosed.notMem_iff_infDist_pos ⟨a, left_mem_segment ℝ a b⟩).1 hw
  refine ⟨_, hpos, ?_⟩
  rintro ⟨a', b'⟩ hd hf
  obtain ⟨w, hw', hdw⟩ := exists_mem_segment_dist_le_max (a := a) (b := b) hf
  have h1 : infDist f (segment ℝ a b) ≤ dist f w := infDist_le_dist_of_mem hw'
  have h2 : max (dist a' a) (dist b' b) < infDist f (segment ℝ a b) := by
    rw [mem_ball, Prod.dist_eq] at hd
    exact hd
  linarith

theorem isOpen_setOf_disjoint_segment_pair {F : Set RealFourSpace} (hF : F.Finite) :
    IsOpen {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F} := by
  have : {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F} = ⋂ f ∈ F, {w : RealFourSpace × RealFourSpace | f ∉ segment ℝ w.1 w.2} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, Set.disjoint_right]
  rw [this]
  exact hF.isOpen_biInter fun f _ => isOpen_setOf_notMem_segment f

theorem isOpen_setOf_disjoint_segment_left {F : Set RealFourSpace} (hF : F.Finite) (y : RealFourSpace) :
    IsOpen {u : RealFourSpace | Disjoint (segment ℝ y u) F} :=
  (isOpen_setOf_disjoint_segment_pair hF).preimage (continuous_const.prodMk continuous_id)

theorem affineSpan_pair_ne_top (y f : RealFourSpace) : line[ℝ, y, f] ≠ ⊤ := by
  intro h
  have h1 : (ℝ ∙ (y -ᵥ f)) = ⊤ := by
    rw [← vectorSpan_pair, ← direction_affineSpan, h, AffineSubspace.direction_top]
  have := finrank_span_le_card (R := ℝ) ({y -ᵥ f} : Set RealFourSpace)
  rw [h1, finrank_top, finrank_euclideanSpace_fin] at this
  simp at this

theorem volume_compl_setOf_disjoint_segment_left {F : Set RealFourSpace} (hF : F.Finite) {y : RealFourSpace} (hy : y ∉ F) :
    volume {u : RealFourSpace | Disjoint (segment ℝ y u) F}ᶜ = 0 := by
  have hsub : {u : RealFourSpace | Disjoint (segment ℝ y u) F}ᶜ ⊆ ⋃ f ∈ F, (line[ℝ, y, f] : Set RealFourSpace) := by
    intro u hu
    simp only [mem_compl_iff, mem_ofPred_eq, Set.not_disjoint_iff] at hu
    obtain ⟨f, hfs, hfF⟩ := hu
    rw [segment_eq_image'] at hfs
    obtain ⟨t, -, rfl⟩ := hfs
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hfF
      exact hy hfF
    refine mem_biUnion hfF ?_
    have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t⁻¹ y (y + t • (u - y))
    rw [AffineMap.lineMap_apply] at this
    convert this using 1
    simp [smul_smul, inv_mul_cancel₀ ht]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hF.countable).2 fun f _ => ?_)
  exact Measure.addHaar_affineSubspace _ _ (affineSpan_pair_ne_top y f)

theorem volume_compl_setOf_disjoint_segment_pair {F : Set RealFourSpace} (hF : F.Finite) :
    volume {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F}ᶜ = 0 := by
  have hm : MeasurableSet {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F}ᶜ :=
    (isOpen_setOf_disjoint_segment_pair hF).measurableSet.compl
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  have h0 : volume F = 0 := hF.measure_zero _
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  exact volume_compl_setOf_disjoint_segment_left hF hx

theorem isOpen_and_null_compl_setOf_disjoint_segment (F : Set RealFourSpace) (hF : F.Finite) : (∀ y ∉ F, IsOpen {u | Disjoint (segment ℝ y u) F} ∧
      volume {u | Disjoint (segment ℝ y u) F}ᶜ = 0) ∧
    IsOpen {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F} ∧
    volume {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F}ᶜ = 0 :=
  ⟨fun y hy => ⟨isOpen_setOf_disjoint_segment_left hF y, volume_compl_setOf_disjoint_segment_left hF hy⟩, isOpen_setOf_disjoint_segment_pair hF, volume_compl_setOf_disjoint_segment_pair hF⟩

end SegmentTransportContinuity
end MonopoleEquations
