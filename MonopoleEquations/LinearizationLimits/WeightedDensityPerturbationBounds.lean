import MonopoleEquations.LinearizationLimits.WeightedDensityAtMaximum
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isConstantBundleMap_blockProjection {B : LiftedPrincipalBundle P 𝒜} {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (E.blockProjection β) :=
  fun a b x _ => by
    show P.positiveAction (B.liftedTransition a b x) * E.blockProjection β = E.blockProjection β * P.positiveAction (B.liftedTransition a b x)
    exact (blockProjection_mul_positiveAction_comm hE _ β).symm

theorem isConstantBundleMap_weightOperator {B : LiftedPrincipalBundle P 𝒜} {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (E.weightOperator n) :=
  fun a b x _ => by
    ext v
    show P.positiveAction (B.liftedTransition a b x) (E.weightOperator n v) = E.weightOperator n (P.positiveAction (B.liftedTransition a b x) v)
    exact (weightOperator_apply_comm_of_commute n _ (fun β => blockProjection_mul_positiveAction_comm hE _ β) v).symm

theorem isMetricConnection_of_ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W}
    (hc : κ.IsMetricConnection (M.ofSameSpinTransitions h).frameGeometry Γ) : κ.IsMetricConnection M.frameGeometry Γ := by
  refine ⟨hc.isMetricOn, fun a b => ⟨(hc.isParallel_pullback a b).contDiffOn, fun x hx i => ?_⟩⟩
  have hO : SpinGaugeMonoid.frameChange (B'.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
    simp only [SpinGaugeMonoid.frameChange, (h a b x hx).1, (h a b x hx).2]
  have e1 : (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B'.liftedTransition a b)) x i =
      (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i := by simp only [Connection.pullback, hO]
  have := (hc.isParallel_pullback a b).frameDeriv_add_comp_eq_comp x hx i
  show _ = κ a b x ∘L (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i
  rw [← e1]
  exact this

theorem integral_ofSameSpinTransitions [MeasurableSpace X] {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl

theorem exists_norm_le_of_continuousOn_prod_isCompact {W : Type} [NormedAddCommGroup W] {U K : Set RealFourSpace} {g : ℝ × RealFourSpace → W}
    (hg : ContinuousOn g (univ ×ˢ U)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ K, ‖g (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hg.mono (prod_mono (subset_univ _) hKU))
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

theorem exists_nonneg_forall_of_monotone {ι : Type} [Fintype ι] (Q : ι → ℝ → Prop) (hmono : ∀ b C C', C ≤ C' → Q b C → Q b C')
    (h : ∀ b, ∃ C, Q b C) : ∃ C, 0 ≤ C ∧ ∀ b, Q b C := by
  choose C hC using h
  refine ⟨∑ b, |C b|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun b => hmono b _ _ ?_ (hC b)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ b))

theorem exists_isCompact_subset_transition_mem [Fact AtlasPropertiesHold] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] :
    ∃ K : Fin 𝒜.numCharts → Set RealFourSpace, (∀ a, IsCompact (K a) ∧ K a ⊆ 𝒜.chartTarget a) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ b, x ∈ 𝒜.overlap a b ∧ 𝒜.transition a b x ∈ K b := by
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  obtain ⟨K, hK, hcov⟩ := (hA 𝒜).exists_compact_shrinking
  refine ⟨K, hK, fun a x hx => ?_⟩
  obtain ⟨b, hb, hbK⟩ := hcov ((𝒜.chart a).symm x)
  exact ⟨b, ⟨hx, hb⟩, interior_subset hbK⟩

theorem exists_norm_perturbation_le [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {B : LiftedPrincipalBundle P 𝒜} (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) :
    ∃ H, 0 ≤ H ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖𝒟.perturbation t a x‖ ≤ H := by
  obtain ⟨K, hK, hcore⟩ := exists_isCompact_subset_transition_mem (𝒜 := 𝒜)
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_forall_of_monotone (fun b C => ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K b, ‖𝒟.perturbation t b y‖ ≤ C)
    (fun b C C' hle h t ht y hy => (h t ht y hy).trans hle)
    (fun b => exists_norm_le_of_continuousOn_prod_isCompact (g := fun z : ℝ × RealFourSpace => 𝒟.perturbation z.1 b z.2) (𝒟.contDiffOn_perturbation b).continuousOn (hK b).1 (hK b).2)
  have hBA : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  have hv : (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle := hBA.selfDualCocycle_isOrthogonalCocycle hBA.adjointCocycle_isOrthogonalCocycle
  refine ⟨C, hC0, fun t ht a x hx => ?_⟩
  obtain ⟨b, hxo, hψ⟩ := hcore a x hx
  rw [(𝒟.isSmoothSection_perturbation t).2 a b x hxo, hv.norm_apply_eq a b x hxo]
  exact hC b t ht _ hψ

theorem exists_coupling_pos_le_and_abs_le {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (hpos : ∀ t f, 0 < 𝒟.coupling t f) :
    ∃ m, 0 < m ∧ ∃ T, 0 ≤ T ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ f, m ≤ 𝒟.coupling t f ∧ |𝒟.coupling t f| ≤ T := by
  have hcont : ∀ f, Continuous fun t => 𝒟.coupling t f := fun f => (continuous_apply f).comp 𝒟.contDiff_coupling.continuous
  have hmin : ∀ f, ∃ mf, 0 < mf ∧ ∀ t ∈ Icc (-1 : ℝ) 2, mf ≤ 𝒟.coupling t f := fun f => by
    obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 2))
      (hcont f).continuousOn
    exact ⟨𝒟.coupling t0 f, hpos t0 f, fun t ht => ht0 ht⟩
  choose mf hmf0 hmf using hmin
  obtain ⟨T, hT0, hT⟩ := exists_nonneg_forall_of_monotone (fun f T => ∀ t ∈ Icc (-1 : ℝ) 2, |𝒟.coupling t f| ≤ T)
    (fun f C C' hle h t ht => (h t ht).trans hle) (fun f => by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont f).continuousOn
      exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩)
  have hS : 0 ≤ ∑ f, 1 / mf f := Finset.sum_nonneg fun f _ => (one_div_pos.2 (hmf0 f)).le
  refine ⟨1 / (1 + ∑ f, 1 / mf f), by positivity, T, hT0, fun t ht f => ⟨?_, hT f t ht⟩⟩
  have h1 : 1 / mf f ≤ 1 + ∑ f, 1 / mf f := by
    have := Finset.single_le_sum (f := fun f => 1 / mf f) (fun g _ => (one_div_pos.2 (hmf0 g)).le)
      (Finset.mem_univ f)
    linarith
  have h2 := one_div_le_one_div_of_le (one_div_pos.2 (hmf0 f)) h1
  rw [one_div_one_div] at h2
  exact h2.trans (hmf f t ht)

end WeightedDensityMaxBound
end MonopoleEquations
