import MonopoleEquations.BubbleTreeModels.CoefficientVanishing
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters

theorem exists_finite_separating_subfamily {ι : Type} (k : ℕ) (F : ι → Module.Dual ℝ (Fin k → ℝ)) (S : Set ι)
    (h : ∀ c : Fin k → ℝ, (∀ x ∈ S, F x c = 0) → c = 0) :
    ∃ (L : ℕ) (x : Fin L → ι), (∀ l, x l ∈ S) ∧ ∀ c, (∀ l, F (x l) c = 0) → c = 0 := by
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℝ (F '' S)
  have hfin : b.Finite := hli.setFinite
  have hmem : ∀ u : hfin.toFinset, ∃ x ∈ S, F x = u.1 := fun u => hbT (hfin.mem_toFinset.1 u.2)
  choose g hgS hgF using hmem
  refine ⟨hfin.toFinset.card, fun l => g (hfin.toFinset.equivFin.symm l), fun l => hgS _,
    fun c hc => h c fun x hx => ?_⟩
  have hb : ∀ u ∈ b, u c = 0 := fun u hu => by
    have := hc (hfin.toFinset.equivFin ⟨u, hfin.mem_toFinset.2 hu⟩)
    dsimp only at this
    rwa [Equiv.symm_apply_apply, hgF] at this
  have hle : Submodule.span ℝ b ≤ LinearMap.ker (Module.Dual.eval ℝ (Fin k → ℝ) c) :=
    Submodule.span_le.2 fun u hu => by simp [hb u hu]
  have : F x ∈ Submodule.span ℝ b := hspan ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  simpa using hle this

theorem sum_smul_proj_apply {k : ℕ} (a c : Fin k → ℝ) :
    (∑ j, a j • (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ)) c = ∑ j, a j * c j := by
  simp [LinearMap.sum_apply]

end ChartTreeParameters

open ChartTreeParameters in
theorem existsNonzeroWeightInjectiveSamples [Fact TwoChartConnectionProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : ExistsNonzeroWeightInjectiveSamples := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT
  have hP := hS.isAdmissible
  have hstar := hS.hasConvexCharts
  choose y l hl hsp using fun i => exists_energySpread_pos 𝒟.metric C hP hT hε (basePoint_mem_source_vertexChart_and_innerCutoff_pos C T i).1
  obtain ⟨R, hR1, hw⟩ := (eventually_one_le_and_weight_ne_zero 𝒟.metric C hP hT hε y l hl hsp).exists
  refine ⟨vertexChart C T, R, isChartAssignment_vertexChart C hT, hR1, referenceParameters C (T.toShape (vertexChart C T) R) y l, fun i => hl i, hw, ?_⟩
  set σ := T.toShape (vertexChart C T) R
  set θ := referenceParameters C σ y l
  obtain ⟨L, x, hxmem, hx⟩ := exists_finite_separating_subfamily k (fun x => ∑ j, T.evalSampleFunctional 𝒟.metric C σ some θ j x • LinearMap.proj j)
    {x : LinearCoordinate σ V p.numWords | x.IsAdmissible} (fun c hc' => by
      have hc : ∀ x : LinearCoordinate σ V p.numWords, x.IsAdmissible → ∑ j, c j * T.evalSampleFunctional 𝒟.metric C σ some θ j x = 0 := fun x hx => by
        have := (sum_smul_proj_apply (fun j => T.evalSampleFunctional 𝒟.metric C σ some θ j x) c).symm.trans (hc' x hx)
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      refine coeff_eq_zero_of_sum_smul_eq_zero hP hT c (sum_smul_baseComponent_eq_zero 𝒟.metric C hP hstar hT y l c fun a φ v hφ => hc _ hφ) ?_ ?_
        (fun i => sum_smul_bubbleComponent_eq_zero 𝒟.metric C hP hT y l i (hl i) c fun φ v hφ => hc _ hφ)
      · ext m
        simp
        exact hc (LinearCoordinate.fstCoord m) trivial
      · ext m
        simp
        exact hc (LinearCoordinate.sndCoord m) trivial)
  refine ⟨L, x, hxmem, fun c hc => hx c fun l' => ?_⟩
  refine (sum_smul_proj_apply (fun j => T.evalSampleFunctional 𝒟.metric C σ some θ j (x l')) c).trans ?_
  rw [← hc l']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

instance instFactExistsNonzeroWeightInjectiveSamples
    [Fact TwoChartConnectionProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : Fact ExistsNonzeroWeightInjectiveSamples := ⟨existsNonzeroWeightInjectiveSamples⟩

end MonopoleEquations
