import MonopoleEquations.BubbleTreeModels.ReferenceParameters
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

theorem tendsto_neckEnergy_toShape_atTop [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    (y : Fin T.numVertices → RealFourSpace) (l : Fin T.numVertices → ℝ) (hl : ∀ i, 0 < l i) (i : Fin T.numVertices) :
    Tendsto (fun R => T.neckEnergy M C (T.toShape (vertexChart C T) R) some (referenceParameters C (T.toShape (vertexChart C T) R) y l) i)
      atTop (𝓝 0) := by
  have hlt : ∀ v u, T.parent v = some u → u < v := fun v u h => (hT.parent_lt_and_basePoint_eq v u h).1
  have e : (T.bubble i).energy + ∑ c, (if T.parent c = some i then T.descendantEnergy c else 0) = T.descendantEnergy i :=
    (subtreeMass_eq_add_sum_children hlt (fun w => (T.bubble w).energy) i).symm
  have hv := tendsto_localMass_localModel_some_large_scale M C hP hT (vertexChart C T i) i (y i) (hl i)
  rw [e] at hv
  have hi := basePoint_mem_source_vertexChart_and_innerCutoff_pos C T i
  simp only [neckEnergy_toShape_referenceParameters M C hT]
  rw [← sub_self (T.descendantEnergy i)]
  refine Tendsto.sub ?_ hv
  cases h : T.parent i with
  | none =>
    have ha : T.attachingPointInChart (vertexChart C T i) i = 𝒜.chart (vertexChart C T i) (T.basePoint i) := by simp [BubbleTree.attachingPointInChart, h]
    simp only [ha, Option.map_none, Option.getD_none]
    exact tendsto_localMass_localModel_none_small_scale M C hT hi.1 h (outerCutoff_eq_one_of_innerCutoff_pos C hi.2)
      (((M T.configuration.time).frame_isSmoothOn _).isInvertible _ ((𝒜.chart _).map_source hi.1))
  | some j =>
    have ha : T.attachingPointInChart (vertexChart C T i) i = T.attachingPoint i := by simp [BubbleTree.attachingPointInChart, h]
    simp only [ha, Option.map_some, Option.getD_some]
    have hj : T.basePoint j ∈ (𝒜.chart (vertexChart C T i)).source := by rw [← (hT.parent_lt_and_basePoint_eq i j h).2.1]; exact hi.1
    exact tendsto_localMass_attachingPoint_small_scale M C hT hj h (hl j)

theorem eventually_one_le_and_weight_ne_zero [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    (hε : 0 < ε₀) (y : Fin T.numVertices → RealFourSpace) (l : Fin T.numVertices → ℝ) (hl : ∀ i, 0 < l i)
    (hsp : ∀ i, 0 < (T.localModel M C (vertexChart C T i) (some i)).energySpread (y i) (l i)) :
    ∀ᶠ R in atTop, 1 ≤ R ∧
      T.weightDensity M C (T.toShape (vertexChart C T) R) some (referenceParameters C (T.toShape (vertexChart C T) R) y l) ε₀ ≠ 0 := by
  set ch := vertexChart C T
  set q : Fin T.numVertices → RealFourSpace := fun i =>
    T.parentInverseChart M C (T.toShape ch 1) some (referenceParameters C (T.toShape ch 1) y l) i
      (T.footPoint (T.toShape ch 1) some (referenceParameters C (T.toShape ch 1) y l) i)
  have E1 : ∀ i, ∀ᶠ R : ℝ in atTop, 1 < R * (T.localModel M C (ch i) (some i)).energySpread (y i) (l i) := fun i =>
    (tendsto_id.atTop_mul_const (hsp i)).eventually_gt_atTop 1
  have E2 : ∀ i, ∀ᶠ R : ℝ in atTop, ‖R⁻¹ • q i‖ < 2 := fun i => by
    have : Tendsto (fun R : ℝ => R⁻¹ • q i) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (q i)
    exact (this.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : RealFourSpace)‖ < 2)))
  have E3 : ∀ i, ∀ᶠ R : ℝ in atTop,
      T.neckEnergy M C (T.toShape ch R) some (referenceParameters C (T.toShape ch R) y l) i < ε₀ / 2 := fun i =>
    (tendsto_neckEnergy_toShape_atTop M C hP hT y l hl i).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_all.2 E1, eventually_all.2 E2, eventually_all.2 E3, eventually_ge_atTop 1]
    with R h1 h2 h3 h4
  refine ⟨h4, ?_⟩
  unfold BubbleTree.weightDensity
  rw [if_pos (isAdmissible_toShape hT)]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => ?_) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  · split_ifs with h
    · exact (chartPoint_mem_and_innerCutoff_pos C a h).2.ne'
    · show unitBallBump (chartBasePoint C a) ≠ 0
      rw [chartBasePoint, dif_neg h, unitBallBump_zero]; exact one_ne_zero
  · have hi := basePoint_mem_source_vertexChart_and_innerCutoff_pos C T i
    obtain ⟨k1, k2⟩ := norm_chartTransition_eq_one hT hi.1
    have hdet := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 ((T.spinFrame i).1 * (T.chartTransition (ch i) i).1) ((T.spinFrame i).2 * (T.chartTransition (ch i) i).2.1)
      (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary i).1, k1, one_mul]) (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary i).2.1, k2, one_mul])).2.1
    dsimp only
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · show (T.localModel M C (ch i) (some i)).innerCutoff (y i) ≠ 0
      simp only [BubbleTree.localModel]
      rw [if_pos hi.1]; exact hi.2.ne'
    · show (T.localModel M C (ch i) (some i)).frame.volumeDensity (y i) / l i ^ 5 ≠ 0
      refine div_ne_zero ?_ (pow_ne_zero _ (hl i).ne')
      simp only [BubbleTree.localModel, Frame.volumeDensity]
      rw [hdet]; norm_num
    · show 1 - smoothStepDown 1 2 (R * (T.localModel M C (ch i) (some i)).energySpread (y i) (l i)) ≠ 0
      refine sub_ne_zero.2 (ne_of_lt ?_).symm
      unfold smoothStepDown
      refine Real.smoothTransition.lt_one_of_lt_one ?_
      have := h1 i
      rw [div_lt_one (by norm_num)]; linarith
    · have key : ∀ x : ℝ, x = 0 → smoothStepDown (1 / 4) (1 / 2) x ≠ 0 := fun x hx => by
        rw [hx]; unfold smoothStepDown
        rw [Real.smoothTransition.one_of_one_le (by norm_num)]; exact one_ne_zero
      exact key _ (scaleRatio_toShape_eq_zero hT _ i)
    · exact (unitBallBump_pos_of_norm_lt_two (h2 i)).ne'
    · unfold smoothStepDown
      refine (Real.smoothTransition.pos_of_pos (div_pos ?_ (by linarith))).ne'
      linarith [h3 i]

end ChartTreeParameters
end MonopoleEquations
