import MonopoleEquations.BubbleTreeModels.WeightDensityFactorization
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

theorem exists_norm_le_and_scale_bounds_of_isCompact {r s : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {σ : BubbleTreeShape 𝒜}
    {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) (hKpos : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) :
    ∃ RK l0 l1 : ℝ, 0 < l0 ∧ (∀ θ ∈ K, ∀ i, ‖(θ.2 i).1‖ ≤ RK) ∧
      ∀ θ ∈ K, ∀ i, l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1 := by
  have c1 : ∀ i, Continuous fun θ : σ.ParameterSpace r s => (θ.2 i).1 := fun i =>
    continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  have c2 : ∀ i, Continuous fun θ : σ.ParameterSpace r s => (θ.2 i).2.1 := fun i =>
    continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  obtain ⟨R1, hR1⟩ := hK.exists_bound_of_continuousOn (f := fun θ : σ.ParameterSpace r s => ∑ i, ‖(θ.2 i).1‖)
    (continuous_finsetSum _ fun i _ => (c1 i).norm).continuousOn
  obtain ⟨R2, hR2⟩ := hK.exists_bound_of_continuousOn (f := fun θ : σ.ParameterSpace r s => ∑ i, (θ.2 i).2.1)
    (continuous_finsetSum _ fun i _ => c2 i).continuousOn
  obtain ⟨R3, hR3⟩ := hK.exists_bound_of_continuousOn (f := fun θ : σ.ParameterSpace r s => ∑ i, ((θ.2 i).2.1)⁻¹)
    (continuousOn_finsetSum _ fun i _ => (c2 i).continuousOn.inv₀ fun θ hθ => (hKpos θ hθ i).ne')
  refine ⟨R1, (max R3 1)⁻¹, R2, inv_pos.2 (lt_max_of_lt_right one_pos), fun θ hθ i => ?_, fun θ hθ i => ⟨?_, ?_⟩⟩
  · have := hR1 θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at this
    exact (Finset.single_le_sum (f := fun i => ‖(θ.2 i).1‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans this
  · have := hR3 θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (inv_pos.2 (hKpos θ hθ i)).le)] at this
    have h1 := (Finset.single_le_sum (f := fun i => ((θ.2 i).2.1)⁻¹) (fun i _ => (inv_pos.2 (hKpos θ hθ i)).le)
      (Finset.mem_univ i)).trans this
    rw [inv_le_comm₀ (lt_max_of_lt_right one_pos) (hKpos θ hθ i)]
    exact h1.trans (le_max_left _ _)
  · have := hR2 θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hKpos θ hθ i).le)] at this
    exact (Finset.single_le_sum (f := fun i => (θ.2 i).2.1) (fun i _ => (hKpos θ hθ i).le)
      (Finset.mem_univ i)).trans this

theorem weightLocallyDistControlled [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] : MomentDistControlledDependence.WeightLocallyDistControlled := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hF hadm
    x₀ hx₀ σ hσ as K hK hKpos
  have hA : AtlasPropertiesHold := Fact.out (p := AtlasPropertiesHold)
  have h𝒜 : 𝒜.IsAdmissible := hA 𝒜
  obtain ⟨U, hUn, hNb⟩ := exists_cutoffControlledNeighbourhood h𝒜 C hF hadm hx₀
  obtain ⟨RK, l0, l1, hl0, hRK, hlam⟩ := exists_norm_le_and_scale_bounds_of_isCompact hK hKpos
  obtain ⟨M, L, -, -, h⟩ := boundedWithLinearDistBoundWhere_weightDensity h𝒜 hF hadm hx₀ hNb hσ hRK hl0 hlam
  exact ⟨U, hUn, L, fun x hx x' hx' θ hθ => by
    have := (h θ x hx x' hx' hθ hθ).2
    rwa [Real.norm_eq_abs] at this⟩

instance instFactWeightLocallyDistControlled [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] : Fact MomentDistControlledDependence.WeightLocallyDistControlled := ⟨weightLocallyDistControlled⟩

end MonopoleEquations.WeightDistControl
