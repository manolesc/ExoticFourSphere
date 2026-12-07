import MonopoleEquations.BubbleTreeModels.SpinorParameterInner
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ModuliLimitConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

lemma ofStabilizedConfiguration_isAdmissible [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    {b ε ε₀ : ℝ} {k : ℕ} (z : StabilizedConfiguration 𝒜 r s V p.numWords) (χ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
    (hR : MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ z) (hF : p.IsOrthonormalSolutionBasis (𝒟.metric z.time) z.configuration χ) :
    (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ z χ).IsAdmissible 𝒟 ε₀ := by
  refine ⟨hR.isSolution, fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v,
    fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v,
    fun i => ⟨hF.1 i, fun v => Fin.elim0 v⟩, ?_, ?_⟩
  · intro i j
    show _ + _ = _
    refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero (fun v _ => Fin.elim0 v))).trans ?_
    rw [add_zero]
    exact hF.2.1 i j
  · intro ξ hξ ψ _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hF.2.2 ξ hξ)
    exact ⟨c, hc.symm, fun v => Fin.elim0 v⟩

lemma isBundleIsomorphism_one (B₁ : LiftedPrincipalBundle P 𝒜) : IsBundleIsomorphism B₁ B₁ (fun _ _ => (1 : GaugeAmbientAlgebra r s)) :=
  ⟨fun _ => ⟨contDiffOn_const, fun _ _ => one_mem _⟩, fun _ _ _ _ => by simp⟩

lemma zero_mem_chiralAdjointL2Kernel (v : TwoChartConnection r s) : (0 : RealFourSpace → V) ∈ v.chiralAdjointL2Kernel P := by
  refine ⟨contDiff_const, fun y => ?_, ?_⟩
  · simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
  · simp

lemma exists_isCompact_mem_nhds {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) (y : Y) :
    ∃ C : Set Y, IsCompact C ∧ C ∈ 𝓝 y := by
  obtain ⟨i, hi⟩ := K.exists_mem_chart_source y
  have ht : (K.chart i) y ∈ (K.chart i).target := (K.chart i).map_source hi
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (K.chart i).open_target _ ht
  refine ⟨(K.chart i).symm '' closedBall (K.chart i y) (δ / 2),
    (isCompact_closedBall _ _).image_of_continuousOn ((K.chart i).continuousOn_symm.mono ?_), ?_⟩
  · exact (closedBall_subset_ball (by linarith)).trans hsub
  · have h1 : (K.chart i).source ∩ (K.chart i) ⁻¹' ball (K.chart i y) (δ / 2) ∈ 𝓝 y :=
      inter_mem ((K.chart i).open_source.mem_nhds hi)
        (((K.chart i).continuousAt hi).preimage_mem_nhds (ball_mem_nhds _ (by linarith)))
    refine mem_of_superset h1 ?_
    rintro y' ⟨h1, h2⟩
    exact ⟨K.chart i y', ball_subset_closedBall h2, (K.chart i).left_inv h1⟩

lemma false_of_tendsto_cocompact_of_tendsto_nhds {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) {ι : Type} (l : Ultrafilter ι)
    (f : ι → Y) (hc : Tendsto f (l : Filter ι) (cocompact Y)) (y : Y) (hy : Tendsto f (l : Filter ι) (𝓝 y)) :
    False := by
  obtain ⟨C, hC, hCy⟩ := exists_isCompact_mem_nhds K y
  have h1 := hy hCy
  have h2 := hc hC.compl_mem_cocompact
  have h3 : ∀ᶠ n in (l : Filter ι), False := by
    filter_upwards [h1, h2] with n hn1 hn2 using hn2 hn1
  exact h3.exists.elim fun _ h => h

lemma tendsto_of_forall_tendsto_apply {ι : Type} {l : Filter ι} {k : ℕ} {f : ι → StandardInnerSpace k} {x : StandardInnerSpace k}
    (h : ∀ j, Tendsto (fun n => f n j) l (𝓝 (x j))) : Tendsto f l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hj : ∀ j, Tendsto (fun n => ‖f n j - x j‖ ^ 2) l (𝓝 0) := fun j => by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (h j)).pow 2)
  have hs : Tendsto (fun n => ∑ j, ‖f n j - x j‖ ^ 2) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hj j
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hs
  simp only [Real.sqrt_zero] at h2
  refine h2.congr (fun n => ?_)
  simp [EuclideanSpace.norm_eq]

lemma norm_sq_eq_sum_sq_apply {k : ℕ} (v : StandardInnerSpace k) : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp

end ModuliLimitConvergence
end MonopoleEquations
