import MonopoleEquations.BubbleTreeModels.BoundedContinuousDensity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

omit [MeasurableSpace X] in
theorem subtreeEnergy_eq_subtreeMass (c : Fin T.numVertices) : T.descendantEnergy c = subtreeMass T.parent (fun w => (T.bubble w).energy) c := rfl

omit [MeasurableSpace X] in
theorem energy_bubble_nonneg (v : Fin T.numVertices) : 0 ≤ (T.bubble v).energy := integral_nonneg fun y => sq_nonneg _

omit [MeasurableSpace X] in
theorem subtreeEnergy_nonneg (c : Fin T.numVertices) : 0 ≤ T.descendantEnergy c := by
  rw [subtreeEnergy_eq_subtreeMass]
  exact Finset.sum_nonneg fun w _ => by split_ifs; exacts [energy_bubble_nonneg w, le_rfl]

omit [MeasurableSpace X] in
theorem energyFunctional_localModel_some (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) (φ : RealFourSpace → ℝ) :
    (T.localModel M C a (some v)).energyFunctional φ = (∫ u, φ u * (T.bubble v).energyDensity u) +
      ∑ c, (if T.parent c = some v then T.descendantEnergy c else 0) * φ (T.attachingPoint c) := by
  simp only [BubbleTree.localModel]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

omit [MeasurableSpace X] in
open Classical in
theorem energyFunctional_localModel_none (a : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) :
    (T.localModel M C a none).energyFunctional φ = (∫ u, φ u * (C.outerCutoff a u * antiSelfDualEnergyDensity ((M T.configuration.time).frame a) (T.configuration.configuration.potential a) u *
      ((M T.configuration.time).frame a).volumeDensity u)) + ∑ c, (if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then
        T.descendantEnergy c * C.outerCutoff a (𝒜.chart a (T.basePoint c)) else 0) * φ (𝒜.chart a (T.basePoint c)) := by
  simp only [BubbleTree.localModel]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

theorem isInvertible_of_injective {f : RealFourSpace →L[ℝ] RealFourSpace} (h : Function.Injective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap h).toContinuousLinearEquiv, by ext; rfl⟩

theorem isInvertible_of_norm_map {f : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖f v‖ = ‖v‖) : f.IsInvertible :=
  isInvertible_of_injective ((injective_iff_map_eq_zero f).2 fun v hv => by simpa [hv] using (h v).symm)

theorem norm_eq_one_of_star_mul_self {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  have : ‖star q * q‖ = 1 := by rw [h, norm_one]
  rw [norm_mul, norm_star] at this
  nlinarith [norm_nonneg q]

theorem norm_inverse_apply_of_norm_map {f : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖f v‖ = ‖v‖) (w : RealFourSpace) : ‖f.inverse w‖ = ‖w‖ := by
  rw [← h, (isInvertible_of_norm_map h).self_apply_inverse]

theorem norm_chartTransition_eq_one (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ‖(T.chartTransition a v).1‖ = 1 ∧ ‖(T.chartTransition a v).2.1‖ = 1 := by
  have h1 := (hT.basePoint_mem_chart_source v).1
  have hu : T.chartTransition a v ∈ unitary (SpinGaugeMonoid r s) := T.bundle.1.liftedTransition_mem_unitary _ _ _
    ⟨(𝒜.chart _).map_source h1, by simpa [(𝒜.chart _).left_inv h1] using hv⟩
  exact ⟨norm_eq_one_of_star_mul_self (congrArg Prod.fst hu.1), norm_eq_one_of_star_mul_self (congrArg (fun x => x.2.1) hu.1)⟩

theorem norm_frame_localModel_apply [Fact LeftRightMulIsDoubleCover] (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source)
    (y w : RealFourSpace) : ‖(T.localModel M C a (some v)).frame y w‖ = ‖w‖ := by
  obtain ⟨k1, k2⟩ := norm_chartTransition_eq_one hT hv
  exact ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary v).1, k1, one_mul])
    (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary v).2.1, k2, one_mul])).1 w

theorem norm_frame_inverse_localModel_apply [Fact LeftRightMulIsDoubleCover] (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hv : T.basePoint v ∈ (𝒜.chart a).source) (y w : RealFourSpace) : ‖((T.localModel M C a (some v)).frame y).inverse w‖ = ‖w‖ :=
  norm_inverse_apply_of_norm_map (norm_frame_localModel_apply M C hT hv y) w

theorem integrable_inv_one_add_norm_sq_pow_four : Integrable fun y : RealFourSpace => (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by
  have := integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := volume) (r := 8) (by simp; norm_num)
  refine this.congr (Eventually.of_forall fun y => ?_)
  have h : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by positivity
  simp only
  rw [show (-8 / 2 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg h, Real.rpow_natCast, inv_pow]

theorem energyDensity_isBoundedContinuous_integrable_nonneg [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    IsBoundedContinuous v.energyDensity ∧ Integrable v.energyDensity ∧ ∀ u, 0 ≤ v.energyDensity u := by
  obtain ⟨⟨D, hD⟩, hc, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP v hv
  have h0 : ∀ u, 0 ≤ v.energyDensity u := fun u => sq_nonneg _
  refine ⟨⟨hc, |D|, fun u => ?_⟩, (integrable_inv_one_add_norm_sq_pow_four.const_mul D).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (h0 u)]; exact hD u), h0⟩
  rw [abs_of_nonneg (h0 u)]
  have h1 : (1 + ‖u‖ ^ 2)⁻¹ ^ 4 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖u‖]))
  calc _ ≤ _ := hD u
    _ ≤ |D| * (1 + ‖u‖ ^ 2)⁻¹ ^ 4 := by gcongr; exact le_abs_self _
    _ ≤ |D| * 1 := by gcongr
    _ = _ := mul_one _

end ChartTreeParameters
end MonopoleEquations
