import MonopoleEquations.BubbleTreeModels.SubtreeEnergyBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

theorem tendsto_localMass_localModel_some_large_scale [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) (y : RealFourSpace) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun R : ℝ => (T.localModel M C a (some v)).localMass y (R * l)) atTop
      (𝓝 ((T.bubble v).energy + ∑ c, if T.parent c = some v then T.descendantEnergy c else 0)) := by
  obtain ⟨-, hi, -⟩ := energyDensity_isBoundedContinuous_integrable_nonneg hP (hT.bubble_isInstanton v)
  set L := ((T.localModel M C a (some v)).frame y).inverse
  have t1 := tendsto_integral_unitBallBump_inv_smul_mul hi L y
  have t2 := tendsto_sum_mul_unitBallBump_smul_inv_atTop (fun c => if T.parent c = some v then T.descendantEnergy c else 0) T.attachingPoint L y
  have := (t1.add t2).comp (tendsto_id.atTop_mul_const hl)
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp, ChartPotentialData.localMass, ChartPotentialData.rescaledCoord, energyFunctional_localModel_some, id, L]

theorem tendsto_localMass_attachingPoint_small_scale [Fact LeftRightMulIsDoubleCover] (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {i j : Fin T.numVertices}
    (hj : T.basePoint j ∈ (𝒜.chart a).source) (hij : T.parent i = some j) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun R : ℝ => (T.localModel M C a (some j)).localMass (T.attachingPoint i) (l / R)) atTop (𝓝 (T.descendantEnergy i)) := by
  set L := ((T.localModel M C a (some j)).frame (T.attachingPoint i)).inverse
  have hL : ∀ v, 1 * ‖v‖ ≤ ‖L v‖ := fun v => by rw [one_mul, norm_frame_inverse_localModel_apply M C hT hj]
  have t1 := tendsto_integral_unitBallBump_smul_mul_zero (fun u => sq_nonneg _ : ∀ u, 0 ≤ (T.bubble j).energyDensity u) one_pos hL (T.attachingPoint i)
  have t2 := tendsto_sum_mul_unitBallBump_smul (fun c => if T.parent c = some j then T.descendantEnergy c else 0) T.attachingPoint one_pos hL (T.attachingPoint i)
  have hs : (∑ c, if T.attachingPoint c = T.attachingPoint i then (if T.parent c = some j then T.descendantEnergy c else 0) else 0) =
      T.descendantEnergy i := by
    rw [Finset.sum_eq_single i]
    · simp [hij]
    · intro c _ hc
      by_cases hp : T.parent c = some j
      · have := (hT.siblings_separated c i hc (hp.trans hij.symm)).2 (by simp [hp])
        simp [this]
      · simp [hp]
    · simp
  have ht : Tendsto (fun R : ℝ => (l / R)⁻¹) atTop atTop := by
    simpa [inv_div] using tendsto_id.atTop_div_const hl
  have := (t1.add t2).comp ht
  rw [zero_add, hs] at this
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp, ChartPotentialData.localMass, ChartPotentialData.rescaledCoord, energyFunctional_localModel_some, L]
  rfl

open Classical in
theorem tendsto_localMass_localModel_none_small_scale (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {i : Fin T.numVertices} (hi : T.basePoint i ∈ (𝒜.chart a).source)
    (hpar : T.parent i = none) (hrt : C.outerCutoff a (𝒜.chart a (T.basePoint i)) = 1)
    (hinv : ((M T.configuration.time).frame a (𝒜.chart a (T.basePoint i))).IsInvertible) :
    Tendsto (fun R : ℝ => (T.localModel M C a none).localMass (𝒜.chart a (T.basePoint i)) (1 / R)) atTop (𝓝 (T.descendantEnergy i)) := by
  set x := 𝒜.chart a (T.basePoint i)
  set L := ((T.localModel M C a none).frame x).inverse
  have hLe : L = ((M T.configuration.time).frame a x).inverse := rfl
  have hκ : 0 < (‖(M T.configuration.time).frame a x‖ + 1)⁻¹ := by positivity
  have hL : ∀ v, (‖(M T.configuration.time).frame a x‖ + 1)⁻¹ * ‖v‖ ≤ ‖L v‖ := fun v => by
    have h1 : ‖v‖ ≤ ‖(M T.configuration.time).frame a x‖ * ‖L v‖ := by
      calc ‖v‖ = ‖(M T.configuration.time).frame a x (L v)‖ := by rw [hLe, hinv.self_apply_inverse]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (L v)]
  have hf : ∀ u, 0 ≤ C.outerCutoff a u * antiSelfDualEnergyDensity ((M T.configuration.time).frame a) (T.configuration.configuration.potential a) u * ((M T.configuration.time).frame a).volumeDensity u := fun u =>
    mul_nonneg (mul_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1 (sq_nonneg _)) (inv_nonneg.2 (abs_nonneg _))
  have t1 := tendsto_integral_unitBallBump_smul_mul_zero hf hκ hL x
  have t2 := tendsto_sum_mul_unitBallBump_smul (fun c => if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then
    T.descendantEnergy c * C.outerCutoff a (𝒜.chart a (T.basePoint c)) else 0) (fun c => 𝒜.chart a (T.basePoint c)) hκ hL x
  have hs : (∑ c, if 𝒜.chart a (T.basePoint c) = x then (if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then
      T.descendantEnergy c * C.outerCutoff a (𝒜.chart a (T.basePoint c)) else 0) else 0) = T.descendantEnergy i := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, if_pos ⟨hpar, hi⟩, hrt, mul_one]
    · intro c _ hc
      by_cases h : 𝒜.chart a (T.basePoint c) = x
      · by_cases hm : T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source
        · exact absurd ((𝒜.chart a).injOn hm.2 hi h) ((hT.siblings_separated c i hc (hm.1.trans hpar.symm)).1 hm.1)
        · rw [if_pos h, if_neg hm]
      · rw [if_neg h]
    · simp
  have ht : Tendsto (fun R : ℝ => (1 / R)⁻¹) atTop atTop := by
    refine tendsto_id.congr' (Eventually.of_forall fun R => ?_)
    simp
  have := (t1.add t2).comp ht
  rw [zero_add, hs] at this
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp, ChartPotentialData.localMass, ChartPotentialData.rescaledCoord, energyFunctional_localModel_none, L]

end ChartTreeParameters
end MonopoleEquations
