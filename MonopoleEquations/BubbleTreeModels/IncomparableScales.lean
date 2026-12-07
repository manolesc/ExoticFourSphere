import MonopoleEquations.BubbleTreeModels.BubbleTreeAncestry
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

theorem false_of_scale_ratio_lt {R x y μ : ℝ} (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) (hr : x / y < R⁻¹ * R⁻¹)
    (h1 : R⁻¹ ≤ μ / y) (h2 : μ / x ≤ R) : False := by
  have hq : x < R⁻¹ * R⁻¹ * y := by rwa [div_lt_iff₀ hy] at hr
  have a1 : R⁻¹ * y ≤ μ := (le_div_iff₀ hy).1 h1
  have a2 : μ ≤ R * x := (div_le_iff₀ hx).1 h2
  have a3 : R * x < R * (R⁻¹ * R⁻¹ * y) := mul_lt_mul_of_pos_left hq hR
  have a4 : R * (R⁻¹ * R⁻¹ * y) = R⁻¹ * y := by field_simp
  linarith

theorem eventually_scales_incomparable_of_descendsFrom (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} (R : ℝ)
    {v w : Fin T.numVertices} (hvw : v ≠ w) (hb : T.DescendsFrom v w) (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ∀ᶠ n in l, ∀ μ : ℝ, μ / lam v n ∈ Icc R⁻¹ R → μ / lam w n ∈ Icc R⁻¹ R → 0 < R → False := by
  by_cases hR : 0 < R
  · rcases eq_or_tendsto_scale_ratio_zero_of_descendsFrom H hb hv with h | h
    · exact absurd h hvw
    have hp : (0 : ℝ) < R⁻¹ * R⁻¹ := by positivity
    filter_upwards [h.eventually (Iio_mem_nhds hp)] with n hn μ h1 h2 _
    exact false_of_scale_ratio_lt hR (scale_pos H a v n) (scale_pos H a w n) hn h2.1 h1.2
  · exact Eventually.of_forall fun _ _ _ _ h => hR h

theorem eventually_rescalingMap_ne_of_basePoint_ne (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} (R : ℝ)
    {v w : Fin T.numVertices} (hpt : T.basePoint v ≠ T.basePoint w) (hv : T.basePoint v ∈ (𝒜.chart a).source)
    (hw : T.basePoint w ∈ (𝒜.chart a).source) : ∀ᶠ n in l, ∀ Y ∈ closedBall (0 : RealFourSpace) R, ∀ Y' ∈ closedBall (0 : RealFourSpace) R,
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y ≠
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y' := by
  have hne : 𝒜.chart a (T.basePoint v) ≠ 𝒜.chart a (T.basePoint w) := fun h => hpt ((𝒜.chart a).injOn hv hw h)
  have hd : 0 < dist (𝒜.chart a (T.basePoint v)) (𝒜.chart a (T.basePoint w)) := dist_pos.2 hne
  set d := dist (𝒜.chart a (T.basePoint v)) (𝒜.chart a (T.basePoint w))
  have hd4 : 0 < d / 4 := by positivity
  obtain ⟨Kv, hKv⟩ := exists_norm_rescalingMap_sub_le_scale H Relation.ReflTransGen.refl hv R
  obtain ⟨Kw, hKw⟩ := exists_norm_rescalingMap_sub_le_scale H Relation.ReflTransGen.refl hw R
  have tv : Tendsto (fun n => Kv * lam v n) l (𝓝 0) := by
    simpa using ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.1.const_mul Kv
  have tw : Tendsto (fun n => Kw * lam w n) l (𝓝 0) := by
    simpa using ((H.tendsto_changeCharts a).scale_pos_and_tendsto w).2.1.const_mul Kw
  filter_upwards [hKv, hKw, tv.eventually (Iio_mem_nhds hd4), tw.eventually (Iio_mem_nhds hd4),
    (tendsto_center_of_mem_source H hv).eventually (ball_mem_nhds _ hd4), (tendsto_center_of_mem_source H hw).eventually (ball_mem_nhds _ hd4)]
    with n h1 h2 h3 h4 h5 h6 Y hY Y' hY' heq
  have e1 := h1 Y hY
  have e2 := h2 Y' hY'
  rw [heq] at e1
  rw [dist_eq_norm] at h5 h6
  have : d ≤ ‖zv a v n - 𝒜.chart a (T.basePoint v)‖ + ‖zv a w n - 𝒜.chart a (T.basePoint w)‖ +
      ‖rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y' - zv a v n‖ +
      ‖rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y' - zv a w n‖ := by
    rw [show d = ‖𝒜.chart a (T.basePoint v) - 𝒜.chart a (T.basePoint w)‖ from dist_eq_norm _ _]
    set Pw := rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y'
    have : 𝒜.chart a (T.basePoint v) - 𝒜.chart a (T.basePoint w) = -(zv a v n - 𝒜.chart a (T.basePoint v)) + (zv a w n - 𝒜.chart a (T.basePoint w))
      - (Pw - zv a v n) + (Pw - zv a w n) := by abel
    rw [this]
    have q1 := norm_add_le (-(zv a v n - 𝒜.chart a (T.basePoint v)) + (zv a w n - 𝒜.chart a (T.basePoint w)) - (Pw - zv a v n))
      (Pw - zv a w n)
    have q2 := norm_sub_le (-(zv a v n - 𝒜.chart a (T.basePoint v)) + (zv a w n - 𝒜.chart a (T.basePoint w))) (Pw - zv a v n)
    have q3 := norm_add_le (-(zv a v n - 𝒜.chart a (T.basePoint v))) (zv a w n - 𝒜.chart a (T.basePoint w))
    rw [norm_neg] at q3
    linarith
  linarith

end BubbleTreeSeparation
end MonopoleEquations
