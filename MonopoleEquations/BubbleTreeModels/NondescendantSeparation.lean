import MonopoleEquations.BubbleTreeModels.IncomparableScales
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeSeparation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem eventually_mul_scale_lt_of_tendsto_ratio (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts)
    {c j : Fin T.numVertices} (K δ : ℝ) (hδ : 0 < δ) (hr : Tendsto (fun n => lam c n / lam j n) l (𝓝 0)) :
    ∀ᶠ n in l, K * lam c n < δ * lam j n := by
  have t : Tendsto (fun n => (|K| + 1) * (lam c n / lam j n)) l (𝓝 0) := by
    simpa using hr.const_mul (|K| + 1)
  filter_upwards [t.eventually (Iio_mem_nhds hδ)] with n hn
  have hj := scale_pos H a j n
  have hc := scale_pos H a c n
  have e : (|K| + 1) * (lam c n / lam j n) * lam j n = (|K| + 1) * lam c n := by field_simp
  have h1 : (|K| + 1) * lam c n < δ * lam j n := by
    rw [← e]; exact mul_lt_mul_of_pos_right hn hj
  have h2 : K * lam c n ≤ (|K| + 1) * lam c n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hc.le
  linarith

theorem eventually_rescalingMap_ne_of_not_descendsFrom [Fact LeftRightMulIsDoubleCover] (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts}
    (R : ℝ) {v w : Fin T.numVertices} (hpt : T.basePoint v = T.basePoint w) (h1 : ¬ T.DescendsFrom v w) (h2 : ¬ T.DescendsFrom w v)
    (hv : T.basePoint v ∈ (𝒜.chart a).source) : ∀ᶠ n in l, ∀ Y ∈ closedBall (0 : RealFourSpace) R, ∀ Y' ∈ closedBall (0 : RealFourSpace) R,
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y ≠
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y' := by
  obtain ⟨j, cv, cw, hne, hcv, hcw, hvc, hwc⟩ := exists_distinct_children_of_not_descendsFrom H.tree_isAdmissible hpt h1 h2
  have hw : T.basePoint w ∈ (𝒜.chart a).source := hpt ▸ hv
  have pcv : T.basePoint cv ∈ (𝒜.chart a).source := by rwa [← basePoint_eq_of_descendsFrom H.tree_isAdmissible hvc]
  have pcw : T.basePoint cw ∈ (𝒜.chart a).source := by rwa [← basePoint_eq_of_descendsFrom H.tree_isAdmissible hwc]
  have pj : T.basePoint j ∈ (𝒜.chart a).source := by rwa [← (H.tree_isAdmissible.parent_lt_and_basePoint_eq _ _ hcv).2.1]
  obtain ⟨rv, y, hy, hzy⟩ := tendsto_scale_ratio_and_rescaling_of_parent H hcv pcv
  obtain ⟨rw', y', hy', hzy'⟩ := tendsto_scale_ratio_and_rescaling_of_parent H hcw pcw
  obtain ⟨Kv, hKv⟩ := exists_norm_rescalingMap_sub_le_scale H hvc hv R
  obtain ⟨Kw, hKw⟩ := exists_norm_rescalingMap_sub_le_scale H hwc hw R
  set O := leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame j).1) (star ((T.changeCharts (ch a)).spinFrame j).2)
  set E := (𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint j))
  have hatt : T.attachingPoint cv ≠ T.attachingPoint cw := (H.tree_isAdmissible.siblings_separated cv cw hne (by rw [hcv, hcw])).2 (by simp [hcv])
  have hE0 : E (O (T.attachingPoint cv - T.attachingPoint cw)) ≠ 0 := by
    intro h0
    have h1 := frame_injective (𝒟 := 𝒟) a T.configuration.time ((𝒜.chart a).map_source pj) (h0.trans (map_zero _).symm)
    exact hatt (sub_eq_zero.1 (leftRightMulCLM_spinFrame_injective H a j (h1.trans (map_zero O).symm)))
  set L := ‖E (O (T.attachingPoint cv - T.attachingPoint cw))‖
  have hL : 0 < L := norm_pos_iff.2 hE0
  have hT : Tendsto (fun n => (𝒟.metric (z n).time).frame a (zv a j n) (O (y n - y' n))) l
      (𝓝 (E (O (T.attachingPoint cv - T.attachingPoint cw)))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (E, O (T.attachingPoint cv - T.attachingPoint cw))).comp
      ((tendsto_frame_center H pj).prodMk_nhds ((O.continuous.tendsto _).comp (hy.sub hy')))
  have hL8 : 0 < L / 8 := by positivity
  filter_upwards [hzy, hzy', hKv, hKw, eventually_mul_scale_lt_of_tendsto_ratio H a Kv (L / 8) hL8 rv, eventually_mul_scale_lt_of_tendsto_ratio H a Kw (L / 8) hL8 rw',
    hT.norm.eventually (Ioi_mem_nhds (half_lt_self hL))] with n ez ez' k1 k2 s1 s2 hbig Y hY Y' hY' heq
  have e1 := k1 Y hY
  have e2 := k2 Y' hY'
  have hj := scale_pos H a j n
  set D := (𝒟.metric (z n).time).frame a (zv a j n)
  have hdiff : zv a cv n - zv a cw n = lam j n • D (O (y n - y' n)) := by
    have q1 := rescalingMap_sub ((𝒟.metric (z n).time).frame a) (zv a j n) (lam j n) ((T.changeCharts (ch a)).spinFrame j) (y n)
    have q2 := rescalingMap_sub ((𝒟.metric (z n).time).frame a) (zv a j n) (lam j n) ((T.changeCharts (ch a)).spinFrame j) (y' n)
    rw [← ez] at q1
    rw [← ez'] at q2
    rw [map_sub, map_sub, smul_sub, ← q1, ← q2]
    abel
  set Pv := rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y
  set Pw := rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y'
  have hsplit : zv a cv n - zv a cw n = -(Pv - zv a cv n) + (Pw - zv a cw n) := by
    rw [heq]; abel
  have hn1 : lam j n * ‖D (O (y n - y' n))‖ ≤ ‖Pv - zv a cv n‖ + ‖Pw - zv a cw n‖ := by
    have := norm_add_le (-(Pv - zv a cv n)) (Pw - zv a cw n)
    rw [norm_neg, ← hsplit, hdiff, norm_smul, Real.norm_of_nonneg hj.le] at this
    exact this
  have hn2 : lam j n * (L / 2) < lam j n * ‖D (O (y n - y' n))‖ := mul_lt_mul_of_pos_left hbig hj
  nlinarith

end BubbleTreeSeparation
end MonopoleEquations
