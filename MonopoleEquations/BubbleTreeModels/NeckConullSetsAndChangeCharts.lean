import MonopoleEquations.BubbleTreeModels.NeckTransitionLimitWithParentVertex
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isOpenConull_iInter {κ : Type} [Finite κ] {G : κ → Set RealFourSpace} (h : ∀ i, IsOpenConull (G i)) : IsOpenConull (⋂ i, G i) :=
  ⟨isOpen_iInter_of_finite fun i => (h i).1, by rw [compl_iInter]; exact measure_iUnion_null fun i => (h i).2⟩

theorem isOpenConull_setOf_apply_notMem_span {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (d : RealFourSpace) :
    IsOpenConull {z | L z ∉ Submodule.span ℝ {d}} := by
  have := isOpenConull_preimage_affine hL 0 (isOpenConull_compl_span_singleton d)
  simpa using this

theorem add_apply_sqrt_smul_eq_rescalingMap [Fact LeftRightMulIsDoubleCover] (e : Frame) (y : RealFourSpace) {lm pl : ℝ} (hl : 0 < lm) (hpl : 0 ≤ pl) (h : ℍ) {z : RealFourSpace}
    (hz : z ≠ 0) {p : ℍ × ℍ} (hp1 : ‖p.1‖ = 1) (hp2 : ‖p.2‖ = 1) :
    y + (lm • (e y ∘L leftRightMulCLM h 1)) (√(pl / lm) • z) =
      rescalingMap e y (√(pl * lm) * ‖z‖) p (‖z‖⁻¹ • leftRightMulCLM p.1 p.2 (leftRightMulCLM h 1 z)) := by
  have e1 : √(pl / lm) * lm = √(pl * lm) := by
    have : √(pl * lm) = √(lm ^ 2 * (pl / lm)) := by congr 1; field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le, mul_comm]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [rescalingMap, map_smul, leftRightMulCLM_star_apply_leftRightMulCLM hp1 hp2, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.comp_apply, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hz', mul_one, e1]

theorem sqrt_div_eq_sqrt_div_sq {x c : ℝ} (hc : 0 < c) : √x / c = √(x / c ^ 2) := by
  rw [Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]

theorem tendsto_sqrt_mul_norm_div_atTop_and_zero {ι : Type} {l : Filter ι} {lc ρ pl lm : ι → ℝ} {zs : ι → RealFourSpace} {P₀ L₀ : ℝ} {z₀ : RealFourSpace}
    (hlc : ∀ n, 0 < lc n) (hρ : ∀ n, 0 < ρ n) (hq : Tendsto (fun n => lc n / ρ n) l (𝓝 0))
    (hP : Tendsto (fun n => pl n / ρ n) l (𝓝 P₀)) (hP0 : 0 < P₀)
    (hL : Tendsto (fun n => lm n / lc n) l (𝓝 L₀)) (hL0 : 0 < L₀) (hz : Tendsto zs l (𝓝 z₀)) (hz0 : z₀ ≠ 0) :
    Tendsto (fun n => √(pl n * lm n) * ‖zs n‖ / lc n) l atTop ∧
      Tendsto (fun n => √(pl n * lm n) * ‖zs n‖ / ρ n) l (𝓝 0) := by
  have hnz : Tendsto (fun n => ‖zs n‖) l (𝓝 ‖z₀‖) := hz.norm
  have hz0' : 0 < ‖z₀‖ := norm_pos_iff.2 hz0
  have ev1 : ∀ᶠ n in l, 0 ≤ pl n := (hP.eventually (lt_mem_nhds hP0)).mono fun n hn =>
    (div_pos_iff_of_pos_right (hρ n)).1 hn |>.le
  have ev2 : ∀ᶠ n in l, 0 ≤ lm n := (hL.eventually (lt_mem_nhds hL0)).mono fun n hn =>
    (div_pos_iff_of_pos_right (hlc n)).1 hn |>.le
  constructor
  · have hR : Tendsto (fun n => ρ n / lc n) l atTop := by
      have : Tendsto (fun n => lc n / ρ n) l (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun n => div_pos (hlc n) (hρ n)⟩
      refine this.inv_tendsto_nhdsGT_zero.congr fun n => ?_
      simp [inv_div]
    have h1 := ((Real.tendsto_sqrt_atTop.comp (hR.atTop_mul_pos (mul_pos hP0 hL0) (hP.mul hL))).atTop_mul_pos
      hz0' hnz)
    refine h1.congr' ?_
    filter_upwards [ev1, ev2] with n h1 h2
    simp only [Function.comp]
    rw [mul_comm (√(pl n * lm n)), mul_div_assoc, mul_comm, sqrt_div_eq_sqrt_div_sq (hlc n)]
    congr 2
    field_simp [(hρ n).ne', (hlc n).ne']
  · have h1 := ((Real.continuous_sqrt.tendsto _).comp ((hP.mul hL).mul hq)).mul hnz
    simp only [mul_zero, Real.sqrt_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [ev1, ev2] with n h1 h2
    simp only [Function.comp]
    rw [mul_comm (√(pl n * lm n)), mul_div_assoc, mul_comm, sqrt_div_eq_sqrt_div_sq (hρ n)]
    congr 2
    field_simp [(hρ n).ne', (hlc n).ne']

theorem add_smul_notMem_of_notMem_span {κ : Type} (f : κ → RealFourSpace) {K : Set RealFourSpace} (hK : K ⊆ range f) {M : RealFourSpace →L[ℝ] RealFourSpace} {Y₀ z₀ : RealFourSpace}
    (hY0 : Y₀ ∉ K) (hz0 : z₀ ≠ 0) (hG : ∀ c, M z₀ ∉ Submodule.span ℝ {f c - Y₀}) :
    ∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • (‖z₀‖⁻¹ • M z₀) ∉ K := by
  intro σ hσ hk
  obtain ⟨c, hc⟩ := hK hk
  rcases hσ.lt_or_eq with hσ | rfl
  · apply hG c
    have hn : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.2 hz0
    have : M z₀ = (σ * ‖z₀‖⁻¹)⁻¹ • (f c - Y₀) := by
      rw [hc, add_sub_cancel_left, smul_smul, smul_smul,
        show (σ * ‖z₀‖⁻¹)⁻¹ * σ * ‖z₀‖⁻¹ = 1 by field_simp, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simp at hk; exact hY0 hk

theorem inv_norm_smul_add_smul_ne_zero {N : RealFourSpace →L[ℝ] RealFourSpace} {d z₀ : RealFourSpace} (hz0 : z₀ ≠ 0) (hG : N z₀ ∉ Submodule.span ℝ {d}) :
    ∀ σ : ℝ, 0 ≤ σ → ‖z₀‖⁻¹ • N z₀ + σ • d ≠ 0 := by
  intro σ _ h
  apply hG
  have : N z₀ = (-(‖z₀‖ * σ)) • d := by
    have h2 : ‖z₀‖⁻¹ • N z₀ = -(σ • d) := eq_neg_of_add_eq_zero_left h
    have h3 := congrArg (fun w => ‖z₀‖ • w) h2
    simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul] at h3
    rw [h3, neg_smul, smul_neg, smul_smul]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem changeCharts_gaugeIdentification {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) {ch' : Fin T.numVertices → Fin 𝒜.numCharts}
    {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (h : ch' v = a) : (T.changeCharts ch').gaugeIdentification v = T.gaugeIdentificationInChart a v := by
  simp only [BubbleTree.changeCharts, BubbleTree.gaugeIdentificationInChart, BubbleTree.chartTransition, h]

theorem changeCharts_attachingPoint {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) {ch' : Fin T.numVertices → Fin 𝒜.numCharts}
    {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (h : ch' v = a) : (T.changeCharts ch').attachingPoint v = T.attachingPointInChart a v := by
  simp only [BubbleTree.changeCharts, BubbleTree.attachingPointInChart, h]

theorem changeCharts_spinFrame {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) {ch' : Fin T.numVertices → Fin 𝒜.numCharts}
    {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (h : ch' v = a) :
    (T.changeCharts ch').spinFrame v = ((T.spinFrame v).1 * (T.chartTransition a v).1, (T.spinFrame v).2 * (T.chartTransition a v).2.1) := by
  simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, h]

theorem continuousOn_transportFromInfinity [FiniteDimensional ℝ V] [Fact TwoChartConnectionProperties] (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    {M : RealFourSpace →L[ℝ] RealFourSpace} (hM : ∀ w, ‖M w‖ = ‖w‖) (Y₀ : RealFourSpace) :
    ContinuousOn (fun z : RealFourSpace => v.transportFromInfinity Y₀ (‖z‖⁻¹ • M z)) {z | z ≠ 0} := by
  have H := ((Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP v hv).2.2.2.2.2.1
  refine H.comp (f := fun z : RealFourSpace => (Y₀, ‖z‖⁻¹ • M z)) (continuousOn_const.prodMk
    ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul M.continuous.continuousOn))
    fun z hz => ⟨mem_univ _, ?_⟩
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp [norm_smul, hM, hz']

end NeckTransitionConvergence
end MonopoleEquations
