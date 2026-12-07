import MonopoleEquations.ConnectionsAndCurvature.TrivializationSign
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} {π : 𝒜.LocalFamily (W →L[ℝ] W)} {O₀ O₁ : Set X} {g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ} {s₀ : ℝ}

structure SignTrivializationGluing (κ : TransitionCocycle 𝒜 W) (π : 𝒜.LocalFamily (W →L[ℝ] W)) (O₀ O₁ : Set X) (g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ)
    (s₀ : ℝ) : Prop where
  isSignTrivialization_left : IsSignTrivialization κ π O₀ g₀
  isSignTrivialization_right : IsSignTrivialization κ π O₁ g₁
  isOpen_left : IsOpen O₀
  isOpen_right : IsOpen O₁
  mem_left_or_mem_right : ∀ p, p ∈ O₀ ∨ p ∈ O₁
  sign_sq_eq_one : s₀ ^ 2 = 1
  mul_eq_sign_of_mem_inter : ∀ p ∈ O₀ ∩ O₁, ∀ i, p ∈ nonvanishingLocus π i → g₀ i p * g₁ i p = s₀

open Classical in
def gluedSigns (O₀ : Set X) (g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ) (s₀ : ℝ) (i : ChartBasisIndex 𝒜 W) (p : X) : ℝ :=
  if p ∈ O₀ then g₀ i p else s₀ * g₁ i p

theorem gluedSigns_sq (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) {i : ChartBasisIndex 𝒜 W} {p : X} (hi : p ∈ nonvanishingLocus π i) :
    gluedSigns O₀ g₀ g₁ s₀ i p ^ 2 = 1 := by
  unfold gluedSigns
  split_ifs with h
  · exact G.isSignTrivialization_left.sq_eq_one i p ⟨hi, h⟩
  · have h1 := (G.mem_left_or_mem_right p).resolve_left h
    rw [mul_pow, G.sign_sq_eq_one, G.isSignTrivialization_right.sq_eq_one i p ⟨hi, h1⟩, one_mul]

theorem gluedSigns_eq_mul_of_mem (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) {i : ChartBasisIndex 𝒜 W} {p : X} (hi : p ∈ nonvanishingLocus π i)
    (h1 : p ∈ O₁) : gluedSigns O₀ g₀ g₁ s₀ i p = s₀ * g₁ i p := by
  unfold gluedSigns
  split_ifs with h
  · have e := G.mul_eq_sign_of_mem_inter p ⟨h, h1⟩ i hi
    have q := G.isSignTrivialization_right.sq_eq_one i p ⟨hi, h1⟩
    linear_combination (-g₀ i p) * q + g₁ i p * e
  · rfl

theorem frameSign_mul_gluedSigns (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) {i j : ChartBasisIndex 𝒜 W} {p : X} (hi : p ∈ nonvanishingLocus π i)
    (hj : p ∈ nonvanishingLocus π j) : frameSign κ π i j p * gluedSigns O₀ g₀ g₁ s₀ j p = gluedSigns O₀ g₀ g₁ s₀ i p := by
  unfold gluedSigns
  split_ifs with h
  · exact G.isSignTrivialization_left.frameSign_mul_eq i j p ⟨⟨hi, hj⟩, h⟩
  · have h1 := (G.mem_left_or_mem_right p).resolve_left h
    rw [← G.isSignTrivialization_right.frameSign_mul_eq i j p ⟨⟨hi, hj⟩, h1⟩]; ring

theorem gluedSigns_eventually_eq (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) {i : ChartBasisIndex 𝒜 W} {p : X}
    (hi : p ∈ nonvanishingLocus π i) : ∀ᶠ q in 𝓝 p, gluedSigns O₀ g₀ g₁ s₀ i q = gluedSigns O₀ g₀ g₁ s₀ i p := by
  refine eventually_eq_of_sq_eq_one ?_ ?_
  · by_cases h : p ∈ O₀
    · have hN : nonvanishingLocus π i ∩ O₀ ∈ 𝓝 p := ((isOpen_nonvanishingLocus H i).inter G.isOpen_left).mem_nhds ⟨hi, h⟩
      refine ((G.isSignTrivialization_left.continuousOn i).continuousAt hN).congr ?_
      filter_upwards [hN] with q hq
      simp [gluedSigns, hq.2]
    · have h1 := (G.mem_left_or_mem_right p).resolve_left h
      have hN : nonvanishingLocus π i ∩ O₁ ∈ 𝓝 p := ((isOpen_nonvanishingLocus H i).inter G.isOpen_right).mem_nhds ⟨hi, h1⟩
      refine ((continuousAt_const (y := s₀)).mul ((G.isSignTrivialization_right.continuousOn i).continuousAt hN)).congr ?_
      filter_upwards [hN] with q hq
      exact (gluedSigns_eq_mul_of_mem G hq.1 hq.2).symm
  · filter_upwards [(isOpen_nonvanishingLocus H i).mem_nhds hi] with q hq
    exact gluedSigns_sq G hq

theorem gluedSigns_smul_localUnitSection_eq_cocycle (G : SignTrivializationGluing κ π O₀ O₁ g₀ g₁ s₀) (H : IsLineProjectionFamily κ π) {i j : ChartBasisIndex 𝒜 W} {p : X}
    (hi : p ∈ nonvanishingLocus π i) (hj : p ∈ nonvanishingLocus π j) :
    gluedSigns O₀ g₀ g₁ s₀ i p • localUnitSection π i p = κ i.1 j.1 (𝒜.chart i.1 p) (gluedSigns O₀ g₀ g₁ s₀ j p • localUnitSection π j p) := by
  rw [map_smul, (cocycle_localUnitSection_eq_frameSign_smul H hi hj).1, smul_smul, mul_comm, frameSign_mul_gluedSigns G hi hj]

end LineBundleSignTrivialization
end MonopoleEquations
