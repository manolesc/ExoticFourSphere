import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace BoundedSolutionChartLimit

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem tendstoSmoothLocally_mono {l : Filter ι} {U U' : Set E} {f : ι → E → W} {f' : E → W} (h : TendstoSmoothLocally l U f f')
    (hU' : IsOpen U') (hs : U' ⊆ U) : TendstoSmoothLocally l U' f f' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩
end

section
variable [Fact TendstoSmoothLocallyClosureProperties] {ι E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (l : Ultrafilter ι)

theorem tendstoSmoothLocally_congr {U : Set E} {f g : ι → E → W} {f' g' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f')
    (he : EqOn g' f' U) (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U).1 f g f' g' h he hl

theorem tendstoSmoothLocally_const {U : Set E} (hU : IsOpen U) {f' : E → W} (h : ContDiffOn ℝ ∞ f' U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => f') f' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U).2.1 f' hU h

theorem tendstoSmoothLocally_const_of_tendsto {U : Set E} (hU : IsOpen U) {c : ι → W} {c' : W} (h : Tendsto c l (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) (fun _ => c') :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U).2.2.1 c c' hU h

theorem tendstoSmoothLocally_prod_mk {U : Set E} {f : ι → E → W} {f' : E → W} {g : ι → E → W'} {g' : E → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (f n x, g n x)) (fun x => (f' x, g' x)) :=
  (((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W' W l U).2.2.2.1 f f' g g' hf hg).1

theorem tendstoSmoothLocally_add {U : Set E} {f g : ι → E → W} {f' g' : E → W}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + g n x) (fun x => f' x + g' x) :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U).2.2.2.2.1 f g f' g' hf hg

theorem tendstoSmoothLocally_comp {U : Set E} {O : Set W} {f : ι → E → W} {f' : E → W} {φ : ι → W → W'} {φ' : W → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hφ : TendstoSmoothLocally (l : Filter ι) O φ φ') (hm : MapsTo f' U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ n (f n x)) (fun x => φ' (f' x)) :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W' W l U).2.2.2.2.2.1 f f' O φ φ' hf hφ hm

theorem tendstoSmoothLocally_clm_comp {U : Set E} {f : ι → E → W} {f' : E → W} (L : W →L[ℝ] W')
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => L (f n x)) (fun x => L (f' x)) :=
  tendstoSmoothLocally_comp l (O := univ) (φ := fun _ => ⇑L) hf
    (tendstoSmoothLocally_const l isOpen_univ L.contDiff.contDiffOn) (mapsTo_univ _ _)

theorem tendstoSmoothLocally_smul {U : Set E} {f : ι → E → W} {f' : E → W} {c : ι → ℝ} {c' : ℝ}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hc : Tendsto c l (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => c n • f n x) (fun x => c' • f' x) := by
  have h := (((Fact.out : TendstoSmoothLocallyClosureProperties) ι E ℝ W W l U).2.2.2.1 (fun n _ => c n) (fun _ => c') f f'
    (tendstoSmoothLocally_const_of_tendsto l hf.isOpen hc) hf).2 (ContinuousLinearMap.lsmul ℝ ℝ)
  simpa using h

theorem tendstoSmoothLocally_finset_sum {κ : Type} {U : Set E} (hU : IsOpen U) (s : Finset κ) (f : κ → ι → E → W)
    (f' : κ → E → W) (h : ∀ i ∈ s, TendstoSmoothLocally (l : Filter ι) U (f i) (f' i)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, f' i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoSmoothLocally_const l hU (f' := fun _ => (0 : W)) contDiffOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoSmoothLocally_add l (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem tendstoSmoothLocally_apply_of_tendsto_time {U : Set E} (hU : IsOpen U) (F : ℝ × E → W) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    {t : ι → ℝ} {t' : ℝ} (ht : Tendsto t l (𝓝 t')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => F (t n, x)) (fun x => F (t', x)) := by
  have h1 : TendstoSmoothLocally (l : Filter ι) U (fun n x => (t n, x)) (fun x => (t', x)) :=
    tendstoSmoothLocally_prod_mk l (tendstoSmoothLocally_const_of_tendsto l hU ht) (tendstoSmoothLocally_const l hU (f' := id) contDiffOn_id)
  exact tendstoSmoothLocally_comp l (O := univ ×ˢ U) (φ := fun _ => F) h1
    (tendstoSmoothLocally_const l (isOpen_univ.prod hU) hF) (fun x hx => ⟨mem_univ _, hx⟩)
end

section
variable {ι : Type} (l : Ultrafilter ι)

theorem exists_tendsto_of_eventually_norm_le {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y] (x : ι → Y) (R : ℝ)
    (h : ∀ᶠ n in (l : Filter ι), ‖x n‖ ≤ R) : ∃ y, Tendsto x l (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Y) R).ultrafilter_le_nhds (l.map x) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with n hn
    simpa using hn)
  exact ⟨y, by simpa [Tendsto, Ultrafilter.coe_map] using hy⟩

theorem eventually_le_two_mul_of_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × E → ℝ} {U Q : Set E}
    {t' : ℝ} (hF : ContinuousOn F (univ ×ˢ U)) (hpos : ∀ y ∈ U, 0 < F (t', y)) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {t : ι → ℝ} (ht : Tendsto t l (𝓝 t')) :
    ∀ᶠ n in (l : Filter ι), ∀ y ∈ Q, F (t', y) ≤ 2 * F (t n, y) := by
  by_contra hc
  have h1 : ∀ᶠ n in (l : Filter ι), ∃ y ∈ Q, 2 * F (t n, y) < F (t', y) := by
    have := (Ultrafilter.eventually_not (f := l)).2 hc
    filter_upwards [this] with n hn
    push Not at hn
    exact hn
  let y : ι → E := fun n => Classical.epsilon fun y => y ∈ Q ∧ 2 * F (t n, y) < F (t', y)
  have hy : ∀ᶠ n in (l : Filter ι), y n ∈ Q ∧ 2 * F (t n, y n) < F (t', y n) := by
    filter_upwards [h1] with n ⟨w, hw⟩
    exact Classical.epsilon_spec (p := fun y => y ∈ Q ∧ 2 * F (t n, y) < F (t', y)) ⟨w, hw⟩
  obtain ⟨y', hy'Q, hy'⟩ := hQ.ultrafilter_le_nhds (l.map y) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hy] with n hn
    exact hn.1)
  have hyt : Tendsto y l (𝓝 y') := by simpa [Tendsto, Ultrafilter.coe_map] using hy'
  have hmem : ∀ᶠ n in (l : Filter ι), (t n, y n) ∈ univ ×ˢ U := by
    filter_upwards [hy] with n hn
    exact ⟨mem_univ _, hQU hn.1⟩
  have hmem' : ∀ᶠ n in (l : Filter ι), (t', y n) ∈ univ ×ˢ U := by
    filter_upwards [hy] with n hn
    exact ⟨mem_univ _, hQU hn.1⟩
  have hc1 : Tendsto (fun n => F (t n, y n)) l (𝓝 (F (t', y'))) :=
    (hF (t', y') ⟨mem_univ _, hQU hy'Q⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht.prodMk_nhds hyt, hmem⟩)
  have hc2 : Tendsto (fun n => F (t', y n)) l (𝓝 (F (t', y'))) :=
    (hF (t', y') ⟨mem_univ _, hQU hy'Q⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hyt, hmem'⟩)
  have hle : 2 * F (t', y') ≤ F (t', y') :=
    le_of_tendsto_of_tendsto (hc1.const_mul 2) hc2 (by
      filter_upwards [hy] with n hn
      exact hn.2.le)
  have := hpos y' (hQU hy'Q)
  linarith
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem chartTarget_diff_image_eq_chartTargetOver_compl (𝒜 : FiniteAtlas X) (S : Finset X) (a : Fin 𝒜.numCharts) :
    𝒜.chartTarget a \ (𝒜.chart a) '' (↑S ∩ (𝒜.chart a).source) = 𝒜.chartTargetOver (↑S)ᶜ a := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun hS => h ⟨_, ⟨hS, (𝒜.chart a).map_target hx⟩, (𝒜.chart a).right_inv hx⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨q, ⟨hq, hqs⟩, hqx⟩
    apply h
    show (𝒜.chart a).symm x ∈ (↑S : Set X)
    rw [← hqx, (𝒜.chart a).left_inv hqs]
    exact hq

theorem globalize_eq_of_mem_source (𝒜 : FiniteAtlas X) {α : Type} {f : 𝒜.LocalFamily α} (hf : 𝒜.IsCompatible f) (a : Fin 𝒜.numCharts) {p : X}
    (hp : p ∈ (𝒜.chart a).source) : 𝒜.globalize f p = f a (𝒜.chart a p) := by
  have hq := (𝒜.exists_mem_chart_source p).choose_spec
  have hov : 𝒜.chart a p ∈ 𝒜.overlap a (𝒜.chartIndex p) := ⟨(𝒜.chart a).map_source hp, by
    simp only [mem_preimage, (𝒜.chart a).left_inv hp]; exact hq⟩
  rw [hf a (𝒜.chartIndex p) _ hov]
  simp [FiniteAtlas.globalize, FiniteAtlas.transition, (𝒜.chart a).left_inv hp]

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem volumeDensity_pos {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) : 0 < e.volumeDensity x := by
  unfold Frame.volumeDensity
  exact inv_pos.2 (abs_pos.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx)))

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  unfold Frame.volumeDensity
  refine ContinuousOn.inv₀ ?_ fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs

theorem setIntegral_mul_volumeDensity_le_integral [T2Space X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
    (hG : G.IntegralProperties) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (h0 : ∀ b, ∀ x ∈ 𝒜.chartTarget b, 0 ≤ f b x)
    (a : Fin 𝒜.numCharts) {Q : Set RealFourSpace} (hQ : IsCompact Q) (hQU : Q ⊆ 𝒜.chartTarget a) :
    ∫ x in Q, f a x * (G.frame a).volumeDensity x ≤ G.integral f := by
  by_cases hI : IntegrableOn (fun x => f a x * (G.frame a).volumeDensity x) Q
  swap
  · rw [integral_undef hI]; exact hG.integral_nonneg h0
  classical
  set φ := 𝒜.chart a with hφ
  set K := φ.symm '' Q with hKdef
  have hKc : IsCompact K := hQ.image_of_continuousOn (φ.continuousOn_symm.mono hQU)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKs : K ⊆ φ.source := by rintro _ ⟨x, hx, rfl⟩; exact φ.map_target (hQU hx)
  have hφK : φ '' K = Q := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [φ.right_inv (hQU hy)]; exact hy
    · intro hx; exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.right_inv (hQU hx)⟩
  have hg0 : ∀ p, 0 ≤ 𝒜.globalize f p := fun p =>
    h0 _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)
  have hint : Integrable (𝒜.globalize f) G.frameVolumeMeasure := hG.integrable_globalize hf
  let F : X → ENNReal := K.piecewise (fun p => ENNReal.ofReal (f a (φ p))) 0
  have hFm : Measurable F := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hKm
    refine ENNReal.continuous_ofReal.comp_continuousOn ((hf.2 a).comp (φ.continuousOn.mono hKs) ?_)
    intro p hp; exact φ.map_source (hKs hp)
  have hvol := volumeDensity_nonneg (G.frame a)
  have e1 : ENNReal.ofReal (∫ x in Q, f a x * (G.frame a).volumeDensity x) =
      ∫⁻ x in Q, ENNReal.ofReal (f a x * (G.frame a).volumeDensity x) :=
    ofReal_integral_eq_lintegral_ofReal hI
      ((ae_restrict_iff' hQ.measurableSet).2 (Eventually.of_forall fun x hx =>
        mul_nonneg (h0 a x (hQU hx)) (hvol x)))
  have e2 : ∫⁻ x in Q, ENNReal.ofReal (f a x * (G.frame a).volumeDensity x) =
      ∫⁻ x in φ '' K, F (φ.symm x) * ENNReal.ofReal ((G.frame a).volumeDensity x) := by
    rw [hφK]
    refine setLIntegral_congr_fun hQ.measurableSet fun x hx => ?_
    have hxK : φ.symm x ∈ K := ⟨x, hx, rfl⟩
    simp only [F, Set.piecewise_eq_of_mem _ _ _ hxK, φ.right_inv (hQU hx)]
    rw [ENNReal.ofReal_mul (h0 a x (hQU hx))]
  have e3 : ∫⁻ x in φ '' K, F (φ.symm x) * ENNReal.ofReal ((G.frame a).volumeDensity x) = ∫⁻ p in K, F p ∂G.frameVolumeMeasure :=
    (hG.lintegral_eq_lintegral_chart a hFm hKm hKs).symm
  have e4 : ∫⁻ p in K, F p ∂G.frameVolumeMeasure = ∫⁻ p in K, ENNReal.ofReal (𝒜.globalize f p) ∂G.frameVolumeMeasure := by
    refine setLIntegral_congr_fun hKm fun p hp => ?_
    simp only [F, Set.piecewise_eq_of_mem _ _ _ hp, globalize_eq_of_mem_source 𝒜 hf.1 a (hKs hp)]
    rfl
  have e5 : ∫⁻ p in K, ENNReal.ofReal (𝒜.globalize f p) ∂G.frameVolumeMeasure ≤ ∫⁻ p, ENNReal.ofReal (𝒜.globalize f p) ∂G.frameVolumeMeasure :=
    setLIntegral_le_lintegral _ _
  have e6 : ENNReal.ofReal (G.integral f) = ∫⁻ p, ENNReal.ofReal (𝒜.globalize f p) ∂G.frameVolumeMeasure :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg0)
  have hfin : ENNReal.ofReal (∫ x in Q, f a x * (G.frame a).volumeDensity x) ≤ ENNReal.ofReal (G.integral f) := by
    rw [e1, e2, e3, e4, e6]; exact e5
  exact (ENNReal.ofReal_le_ofReal_iff (hG.integral_nonneg h0)).1 hfin
end

end BoundedSolutionChartLimit
end MonopoleEquations
