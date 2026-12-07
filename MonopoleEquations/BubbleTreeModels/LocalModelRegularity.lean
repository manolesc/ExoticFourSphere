import MonopoleEquations.BubbleTreeModels.RegularLocalModelContinuity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ} (C : ChartCutoffs 𝒜)

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  have c : ∀ i, ContDiffOn ℝ ∞ (fun y => A y i) U := fun i => contDiffOn_piLp_iff.1 hA i
  unfold fieldStrength
  exact contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
    (((he.contDiffOn_directionalDeriv (c j) i).sub (he.contDiffOn_directionalDeriv (c i) j)).add
      ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (c i)).clm_apply (c j))).sub
      (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (c k))

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A (Frame.isSmoothOn_flat he.isOpen) he contDiffOn_id
    (mapsTo_id U) (fun x hx => by
      rw [fderiv_id]; change _ = e x ∘L (e x).inverse; rw [(he.isInvertible x hx).self_comp_inverse]; rfl) hA).1

omit [MeasurableSpace X] in
theorem tsupport_innerCutoff_subset_outerCutoff (a : Fin 𝒜.numCharts) : tsupport (C.innerCutoff a) ⊆ tsupport (C.outerCutoff a) := fun x hx =>
  subset_tsupport _ (by
    have : C.outerCutoff a x = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x hx
    simp [this])

omit [MeasurableSpace X] in
theorem isCompact_tsupport_innerCutoff (a : Fin 𝒜.numCharts) : IsCompact (tsupport (C.innerCutoff a)) :=
  (C.hasCompactSupport_outerCutoff a).1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_innerCutoff_subset_outerCutoff C a)

omit [MeasurableSpace X] in
theorem subtreeEnergy_nonneg (c : Fin T.numVertices) : 0 ≤ T.descendantEnergy c := by
  unfold BubbleTree.descendantEnergy
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact integral_nonneg fun y => sq_nonneg _
  · exact le_rfl

def localModelDomain (𝒜 : FiniteAtlas X) {n : ℕ} (a : Fin 𝒜.numCharts) : Option (Fin n) → Set RealFourSpace
  | none => 𝒜.chartTarget a
  | some _ => univ

theorem isRegularOn_localModel_root [Fact FieldStrengthPullbackNaturality] (hs : 𝒜.HasConvexCharts) (hT : T.IsAdmissible 𝒟 ε₀) (a : Fin 𝒜.numCharts) :
    IsRegularOn (T.localModel 𝒟.metric C a none) (𝒜.chartTarget a) := by
  have he := (𝒟.metric T.configuration.time).frame_isSmoothOn a
  have hA : ContDiffOn ℝ ∞ (T.configuration.configuration.potential a) (𝒜.chartTarget a) := hT.isSolution.isSmoothConfiguration.isConnection.smooth a
  refine ⟨hs a, contDiffOn_coordinatePotential he hA, he, ⟨(C.contDiff_innerCutoff_outerCutoff a).2.continuous, (C.hasCompactSupport_outerCutoff a).2⟩,
    ⟨(C.contDiff_innerCutoff_outerCutoff a).1.continuous, (tsupport_innerCutoff_subset_outerCutoff C a).trans (C.hasCompactSupport_outerCutoff a).2, fun y => (C.cutoffs_nonneg_le_one a y).1⟩,
    fun j => ((hT.component_mem j).1.1.1.1 a).continuousOn, ?_⟩
  set f : RealFourSpace → ℝ := fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a) u * ((𝒟.metric T.configuration.time).frame a).volumeDensity u with hf
  have hc : Continuous f := continuous_iff_continuousAt.2 fun u => by
    simp only [hf, mul_assoc]
    refine continuousAt_comp_smul_of_mem_tsupport (C.contDiff_innerCutoff_outerCutoff a).2.continuous continuousAt_id fun hu => ?_
    have hu := he.isOpen.mem_nhds ((C.hasCompactSupport_outerCutoff a).2 hu)
    exact (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.continuousAt.comp
      ((contDiffOn_fieldStrength he hA).continuousOn.continuousAt hu)).norm.pow 2).mul (he.contDiffOn_volumeDensity.continuousOn.continuousAt hu)
  have hk : HasCompactSupport f := (C.hasCompactSupport_outerCutoff a).1.mul_right.mul_right
  classical
  refine isBoundedDensityPlusAtoms_of_eq_integral_add_sum (f := f) ⟨hc, hk.exists_bound_of_continuous hc⟩ (hc.integrable_of_hasCompactSupport hk)
    (fun u => mul_nonneg (mul_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1 (sq_nonneg _)) (inv_nonneg.2 (abs_nonneg _)))
    (fun c => if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then T.descendantEnergy c * C.outerCutoff a (𝒜.chart a (T.basePoint c)) else 0)
    (fun c => ?_) (fun c => 𝒜.chart a (T.basePoint c)) _ fun φ => ?_
  · split_ifs
    · exact mul_nonneg (subtreeEnergy_nonneg c) (C.cutoffs_nonneg_le_one a _).2.2.1
    · exact le_rfl
  · simp only [BubbleTree.localModel, hf]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring

theorem norm_localModel_frame_apply_vertex [Fact LeftRightMulIsDoubleCover] (hT : T.IsAdmissible 𝒟 ε₀) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source)
    (y w : RealFourSpace) : ‖(T.localModel 𝒟.metric C a (some v)).frame y w‖ = ‖w‖ := by
  have h1 := (hT.basePoint_mem_chart_source v).1
  have hu : T.chartTransition a v ∈ unitary (SpinGaugeMonoid r s) := T.bundle.1.liftedTransition_mem_unitary _ _ _
    ⟨(𝒜.chart _).map_source h1, by simpa [(𝒜.chart _).left_inv h1] using hv⟩
  have k1 : ‖(T.chartTransition a v).1‖ = 1 := norm_eq_one_of_star_mul_self_eq_one (congrArg Prod.fst hu.1)
  have k2 : ‖(T.chartTransition a v).2.1‖ = 1 := norm_eq_one_of_star_mul_self_eq_one (congrArg (fun x => x.2.1) hu.1)
  exact ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary v).1, k1, one_mul])
    (by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary v).2.1, k2, one_mul])).1 w

theorem integrable_inv_one_add_norm_sq_pow_four : Integrable fun y : RealFourSpace => (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by
  have := integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := volume) (r := 8) (by simp; norm_num)
  refine this.congr (Eventually.of_forall fun y => ?_)
  have h : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by positivity
  simp only
  rw [show (-8 / 2 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg h, Real.rpow_natCast, inv_pow]

theorem isRegularOn_univ_localModel_vertex [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) : IsRegularOn (T.localModel 𝒟.metric C a (some v)) univ := by
  obtain ⟨⟨D, hD⟩, hc, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP (T.bubble v) (hT.bubble_isInstanton v)
  have h0 : ∀ u, 0 ≤ (T.bubble v).energyDensity u := fun u => sq_nonneg _
  classical
  refine ⟨convex_univ, (hT.bubble_isInstanton v).contDiff_potential.contDiffOn,
    ⟨isOpen_univ, contDiffOn_const, fun y _ => isInvertible_of_norm_map_eq (norm_localModel_frame_apply_vertex C hT hv y)⟩,
    ⟨continuous_const, subset_univ _⟩, ⟨continuous_const, subset_univ _, fun y => ?_⟩,
    fun j => ((P.quaternionMul _).continuous.comp ((hT.component_mem j).2 v).1.continuous).continuousOn, ?_⟩
  · simp only [BubbleTree.localModel, if_pos hv]
    exact (C.cutoffs_nonneg_le_one a _).1
  refine isBoundedDensityPlusAtoms_of_eq_integral_add_sum (f := (T.bubble v).energyDensity) ⟨hc, |D|, fun u => ?_⟩
    ((integrable_inv_one_add_norm_sq_pow_four.const_mul D).mono' hc.aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (h0 u)]; exact hD u)) h0
    (fun c => if T.parent c = some v then T.descendantEnergy c else 0)
    (fun c => ?_) T.attachingPoint _ fun φ => ?_
  · rw [abs_of_nonneg (h0 u)]
    have h1 : (1 + ‖u‖ ^ 2)⁻¹ ^ 4 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖u‖]))
    calc _ ≤ _ := hD u
      _ ≤ |D| * (1 + ‖u‖ ^ 2)⁻¹ ^ 4 := by gcongr; exact le_abs_self _
      _ ≤ |D| * 1 := by gcongr
      _ = _ := mul_one _
  · split_ifs
    · exact subtreeEnergy_nonneg c
    · exact le_rfl
  · simp only [BubbleTree.localModel]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring

end BubbleTreeContinuity
end MonopoleEquations
