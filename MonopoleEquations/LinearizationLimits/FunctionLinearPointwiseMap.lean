import MonopoleEquations.LinearizationLimits.FunctionLinearLocalization
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FunctionLinearTensoriality

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

def IsFunctionLinear (Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections) : Prop := ∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
  ∀ u v : κ.smoothSections, (∀ a x, v.1 a x = 𝒜.localize f a x • u.1 a x) → ∀ a x, (Q v).1 a x = 𝒜.localize f a x • (Q u).1 a x

theorem apply_eq_zero_of_eventually_eq_zero (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) {Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (hQ : IsFunctionLinear Q) (u : κ.smoothSections)
    (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (h0 : ∀ᶠ y in 𝓝 x, u.1 a y = 0) : (Q u).1 a x = 0 := by
  have hUo := (hA 𝒜).isOpen_chartTarget a
  have hN : {y | u.1 a y = 0} ∩ 𝒜.chartTarget a ∈ 𝓝 x := inter_mem h0 (hUo.mem_nhds hx)
  obtain ⟨b, hb, hbc, hbs, hb1⟩ := exists_contDiff_hasCompactSupport_eventually_eq_one hN
  have hbsU : tsupport b ⊆ 𝒜.chartTarget a := hbs.trans inter_subset_right
  obtain ⟨f, hf, hfl⟩ := exists_contMDiff_localize_eq_extendByZero hA hE a hb hbc hbsU
  have hext := (extendByZero_mem_smoothSections hE (trivial_isOrthogonalCocycle (𝒜 := 𝒜)) a hb hbc hbsU).2
  have hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => 1 - f p) := contMDiff_const.sub hf
  obtain ⟨⟨-, hi⟩, hj⟩ := mem_smoothSections_iff.1 u.2
  have key : ∀ c z, u.1 c z = 𝒜.localize (fun p => 1 - f p) c z • u.1 c z := by
    intro c z
    by_cases hz : z ∈ 𝒜.chartTarget c
    swap
    · rw [hj c z hz]; simp
    have e1 : 𝒜.localize (fun p => 1 - f p) c z = 1 - 𝒜.localize f c z := rfl
    rw [e1, hfl c z hz]
    unfold TransitionCocycle.extendByZero
    split_ifs with hov
    · by_cases hbz : b (𝒜.transition c a z) = 0
      · simp [TransitionCocycle.trivial, hbz]
      · have hmem : 𝒜.transition c a z ∈ tsupport b := subset_tsupport b hbz
        have h0' : u.1 a (𝒜.transition c a z) = 0 := (hbs hmem).1
        rw [hi c a z hov, h0']; simp
    · simp
  have := hQ _ hh u u key a x
  rw [this]
  have hbx : b x = 1 := hb1.self_of_nhds
  have e2 : 𝒜.localize (fun p => 1 - f p) a x = 0 := by
    show 1 - 𝒜.localize f a x = 0
    rw [hfl a x hx, hext x hx, hbx]; ring
  rw [e2, zero_smul]

theorem apply_eq_of_eventually_eq (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) {Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (hQ : IsFunctionLinear Q) (u v : κ.smoothSections)
    (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (h : ∀ᶠ y in 𝓝 x, u.1 a y = v.1 a y) :
    (Q u).1 a x = (Q v).1 a x := by
  have := apply_eq_zero_of_eventually_eq_zero hA hE hQ (u - v) a hx (by
    filter_upwards [h] with y hy
    simp [hy])
  simpa [map_sub, sub_eq_zero] using this

def pointwiseMapOfSections (Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections) (S : Fin 𝒜.numCharts → RealFourSpace → W → 𝒜.LocalFamily W) (hS : ∀ a x w, S a x w ∈ κ.smoothSections) :
    𝒜.LocalFamily (W →L[ℝ] W) := fun a x =>
  ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ W i)).smulRight
    ((Q ⟨S a x (stdOrthonormalBasis ℝ W i), hS a x _⟩).1 a x)

theorem pointwiseMapOfSections_apply (Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections) (S : Fin 𝒜.numCharts → RealFourSpace → W → 𝒜.LocalFamily W)
    (hS : ∀ a x w, S a x w ∈ κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (w : W) :
    pointwiseMapOfSections Q S hS a x w = ∑ i, ⟪stdOrthonormalBasis ℝ W i, w⟫ •
      (Q ⟨S a x (stdOrthonormalBasis ℝ W i), hS a x _⟩).1 a x := by
  simp [pointwiseMapOfSections]

end FunctionLinearTensoriality
end MonopoleEquations
