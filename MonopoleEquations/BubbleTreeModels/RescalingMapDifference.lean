import MonopoleEquations.BubbleTreeModels.BubbleTreeSeparationBasic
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

theorem scale_pos (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (n : ι) : 0 < lam v n := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n

theorem eq_or_tendsto_scale_ratio_zero_of_descendsFrom (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v c : Fin T.numVertices}
    (h : T.DescendsFrom v c) (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    v = c ∨ Tendsto (fun n => lam v n / lam c n) l (𝓝 0) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c hvb hbc ih =>
    right
    have hb : T.basePoint b ∈ (𝒜.chart a).source := by rwa [← basePoint_eq_of_descendsFrom H.tree_isAdmissible hvb]
    have e2 := (tendsto_scale_ratio_and_rescaling_of_parent H hbc hb).1
    rcases ih with rfl | ih
    · exact e2
    · have := ih.mul e2
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      exact div_mul_div_cancel₀ (scale_pos H a b n).ne'

theorem eventually_norm_le_norm_add_one {F : ι → RealFourSpace →L[ℝ] RealFourSpace} {F₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : Tendsto F l (𝓝 F₀)) :
    ∀ᶠ n in l, ‖F n‖ ≤ ‖F₀‖ + 1 :=
  (h.norm.eventually (Iio_mem_nhds (lt_add_one ‖F₀‖))).mono fun _ h => h.le

theorem rescalingMap_sub (e : Frame) (x : RealFourSpace) (μ : ℝ) (pq : ℍ × ℍ) (Y : RealFourSpace) :
    rescalingMap e x μ pq Y - x = μ • e x (leftRightMulCLM (star pq.1) (star pq.2) Y) := by
  simp [rescalingMap]

theorem exists_norm_rescalingMap_sub_le_scale (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v c : Fin T.numVertices}
    (h : T.DescendsFrom v c) (hv : T.basePoint v ∈ (𝒜.chart a).source) (R : ℝ) : ∃ K : ℝ, ∀ᶠ n in l,
      ∀ Y ∈ closedBall (0 : RealFourSpace) R, ‖rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n)
        ((T.changeCharts (ch a)).spinFrame v) Y - zv a c n‖ ≤ K * lam c n := by
  induction h with
  | refl =>
    set O := leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2)
    refine ⟨(‖(𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint v))‖ + 1) * (‖O‖ * R), ?_⟩
    filter_upwards [eventually_norm_le_norm_add_one (tendsto_frame_center H hv)] with n hn Y hY
    rw [rescalingMap_sub, norm_smul, Real.norm_of_nonneg (scale_pos H a v n).le]
    have hY' : ‖Y‖ ≤ R := by simpa using hY
    have h1 : ‖(𝒟.metric (z n).time).frame a (zv a v n) (O Y)‖ ≤ ‖(𝒟.metric (z n).time).frame a (zv a v n)‖ * (‖O‖ * ‖Y‖) :=
      ((𝒟.metric (z n).time).frame a (zv a v n)).le_opNorm_of_le (O.le_opNorm Y)
    have h2 : ‖(𝒟.metric (z n).time).frame a (zv a v n)‖ * (‖O‖ * ‖Y‖) ≤
        (‖(𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint v))‖ + 1) * (‖O‖ * R) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_left hY' (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (scale_pos H a v n).le
    linarith
  | @tail b c hvb hbc ih =>
    have hb : T.basePoint b ∈ (𝒜.chart a).source := by rwa [← basePoint_eq_of_descendsFrom H.tree_isAdmissible hvb]
    have hc : T.basePoint c ∈ (𝒜.chart a).source := by rwa [← (H.tree_isAdmissible.parent_lt_and_basePoint_eq _ _ hbc).2.1]
    obtain ⟨K, hK⟩ := ih
    obtain ⟨e2, y, hy, hzy⟩ := tendsto_scale_ratio_and_rescaling_of_parent H hbc hb
    set O := leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame c).1) (star ((T.changeCharts (ch a)).spinFrame c).2)
    refine ⟨|K| + (‖(𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint c))‖ + 1) * (‖O‖ * (‖T.attachingPoint b‖ + 1)), ?_⟩
    have hyb : ∀ᶠ n in l, ‖y n‖ ≤ ‖T.attachingPoint b‖ + 1 :=
      (hy.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
    have hr : ∀ᶠ n in l, lam b n / lam c n < 1 := e2.eventually (Iio_mem_nhds one_pos)
    filter_upwards [hK, hzy, eventually_norm_le_norm_add_one (tendsto_frame_center H hc), hyb, hr] with n hK hzy hn hyb hr Y hY
    have hlc := scale_pos H a c n
    have hlb : lam b n ≤ lam c n := by
      have := (div_lt_one hlc).1 hr; exact this.le
    have hdec : rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y - zv a c n =
        (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y - zv a b n) +
        (zv a b n - zv a c n) := by abel
    have h3 : ‖zv a b n - zv a c n‖ ≤ lam c n *
        ((‖(𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint c))‖ + 1) * (‖O‖ * (‖T.attachingPoint b‖ + 1))) := by
      rw [hzy, rescalingMap_sub, norm_smul, Real.norm_of_nonneg hlc.le]
      refine mul_le_mul_of_nonneg_left ?_ hlc.le
      exact (((𝒟.metric (z n).time).frame a (zv a c n)).le_opNorm_of_le (O.le_opNorm_of_le hyb)).trans
        (mul_le_mul_of_nonneg_right hn (by positivity))
    have h4 := hK Y hY
    have h5 : K * lam b n ≤ |K| * lam c n :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (scale_pos H a b n).le).trans
        (mul_le_mul_of_nonneg_left hlb (abs_nonneg K))
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    nlinarith

end BubbleTreeSeparation
end MonopoleEquations
