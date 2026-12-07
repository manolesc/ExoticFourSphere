import MonopoleEquations.BubbleTreeModels.RescalingUniformBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem energySpread_ofStabilizedConfiguration {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V N)
    (χ : Fin k → ThickenedTargetSpace 𝒜 V N) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) (y : RealFourSpace) (μ : ℝ) :
    ((BubbleTree.ofStabilizedConfiguration B' z χ).localModel M C a none).energySpread y μ =
      massWeightedVariance (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((M z.time).frame a) (z.configuration.potential a) u * ((M z.time).frame a).volumeDensity u) ((M z.time).frame a y) y μ := by
  have hν : ∀ φ, ((BubbleTree.ofStabilizedConfiguration B' z χ).localModel M C a none).energyFunctional φ =
      ∫ u, φ u * (C.outerCutoff a u * antiSelfDualEnergyDensity ((M z.time).frame a) (z.configuration.potential a) u * ((M z.time).frame a).volumeDensity u) := by
    intro φ; simp only [BubbleTree.localModel, BubbleTree.ofStabilizedConfiguration]
    rw [add_eq_left]; exact Finset.sum_eq_zero fun c _ => Fin.elim0 c
  have hfr : ((BubbleTree.ofStabilizedConfiguration B' z χ).localModel M C a none).frame = (M z.time).frame a := rfl
  unfold ChartPotentialData.energySpread ChartPotentialData.localMass ChartPotentialData.rescaledCoord
  simp only [hν, hfr, massWeightedVariance, rescaledPairing, bumpMul, mul_one]

theorem rescalingMap_one_one [Fact LeftRightMulIsDoubleCover] (e : Frame) (y : RealFourSpace) (μ : ℝ) (w : RealFourSpace) :
    rescalingMap e y μ (1, 1) w = y + μ • e y w := by
  simp [rescalingMap, (Fact.out : LeftRightMulIsDoubleCover).2.1]

theorem contDiffOn_apply_component {A : GaugePotential r s} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) (q : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y q) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_apply_component hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_apply_component hA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_apply_component hA i)).clm_apply (contDiffOn_apply_component hA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_apply_component hA k))

theorem continuousOn_antiSelfDualEnergyDensity {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContinuousOn (antiSelfDualEnergyDensity e A) U := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  exact (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (contDiffOn_fieldStrength he hA).continuousOn).norm).pow 2

theorem continuousOn_det {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn (fun x => (e x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  unfold Frame.volumeDensity
  exact ((continuousOn_det he).abs).inv₀ fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))

theorem tsupport_innerCutoff_subset_and_isCompact (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) :
    tsupport (C.innerCutoff a) ⊆ 𝒜.chartTarget a ∧ IsCompact (tsupport (C.innerCutoff a)) := by
  have h1 : tsupport (C.innerCutoff a) ⊆ tsupport (C.outerCutoff a) := fun x hx => by
    have := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x hx
    exact subset_tsupport _ (by simp [Function.mem_support, this])
  exact ⟨h1.trans (C.hasCompactSupport_outerCutoff a).2, (C.hasCompactSupport_outerCutoff a).1.of_isClosed_subset (isClosed_tsupport _) h1⟩

theorem cutoffEnergyDensity_continuous_compact_nonneg (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) {e : Frame} {A : GaugePotential r s} (he : e.IsSmoothOn (𝒜.chartTarget a))
    (hA : ContDiffOn ℝ ∞ A (𝒜.chartTarget a)) :
    Continuous (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity e A u * e.volumeDensity u) ∧
      HasCompactSupport (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity e A u * e.volumeDensity u) ∧
      0 ≤ (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity e A u * e.volumeDensity u) := by
  refine ⟨?_, ?_, fun u => ?_⟩
  · have : (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity e A u * e.volumeDensity u) = fun u => C.outerCutoff a u * (antiSelfDualEnergyDensity e A u * e.volumeDensity u) := by
      funext u; ring
    rw [this]
    exact continuous_mul_of_tsupport_subset (𝒜.chart a).open_target (C.contDiff_innerCutoff_outerCutoff a).2.continuous (C.hasCompactSupport_outerCutoff a).2
      ((continuousOn_antiSelfDualEnergyDensity he hA).mul (continuousOn_volumeDensity he))
  · exact ((C.hasCompactSupport_outerCutoff a).1.mul_right).mul_right
  · simp only [Pi.zero_apply]
    refine mul_nonneg (mul_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1 (by unfold antiSelfDualEnergyDensity; positivity)) ?_
    unfold Frame.volumeDensity; positivity

theorem norm_components_eq_one_of_mem_unitary (k : SpinGaugeMonoid r s) (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 := by
  have h := Unitary.star_mul_self_of_mem hk
  have h1 : star k.1 * k.1 = 1 := congrArg Prod.fst h
  have h2 : star k.2.1 * k.2.1 = 1 := congrArg (fun x => x.2.1) h
  have key : ∀ q : ℍ, star q * q = 1 → ‖q‖ = 1 := fun q hq => by
    have e0 : ((Quaternion.normSq q : ℝ) : ℍ) = ((1 : ℝ) : ℍ) := by
      rw [← Quaternion.star_mul_self, hq]; rfl
    have e1 := Quaternion.coe_injective e0
    rw [Quaternion.normSq_eq_norm_mul_self] at e1
    nlinarith [norm_nonneg q]
  exact ⟨key _ h1, key _ h2⟩

theorem leftRightMulCLM_star_apply_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) :
    leftRightMulCLM (star p) (star q) (leftRightMulCLM p q v) = v := by
  have hs : ∀ x : ℍ, ‖x‖ = 1 → star x * x = 1 := fun x hx => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hx, mul_one]; rfl
  have := (Fact.out : LeftRightMulIsDoubleCover).1 (star p) (star q) p q
  rw [hs p hp, hs q hq, (Fact.out : LeftRightMulIsDoubleCover).2.1] at this
  calc leftRightMulCLM (star p) (star q) (leftRightMulCLM p q v) = (leftRightMulCLM (star p) (star q) * leftRightMulCLM p q) v := rfl
    _ = v := by rw [← this]; rfl

theorem exists_eventually_lt_of_not_tendsto_atTop {ι : Type} {l : Ultrafilter ι} {q : ι → ℝ} (h : ¬Tendsto q l atTop) :
    ∃ K, ∀ᶠ n in (l : Filter ι), q n < K := by
  rw [Filter.tendsto_atTop] at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK⟩

end EnergyConcentrationRescaling
end MonopoleEquations
