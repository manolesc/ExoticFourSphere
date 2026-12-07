import MonopoleEquations.ThinTubeGluing.TubeCoveringSmoothLocalSection
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace TubeCoveringTopology

theorem covariantDeriv_congr_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) {u₁ u₂ : RealFourSpace → W} {x : RealFourSpace}
    (h : u₁ =ᶠ[𝓝 x] u₂) : covariantDeriv e (0 : Connection W) u₁ x = covariantDeriv e (0 : Connection W) u₂ x := by
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem covariantDeriv_eq_zero_of_eventuallyEq_const (e : Frame) {u : RealFourSpace → ℝ} {x : RealFourSpace} (c : ℝ) (h : u =ᶠ[𝓝 x] fun _ => c) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  rw [covariantDeriv_congr_of_eventuallyEq e h]
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem covariantDeriv_comp (e : Frame) (F : ℝ → ℝ) {g : RealFourSpace → ℝ} {x : RealFourSpace} (hF : DifferentiableAt ℝ F (g x))
    (hg : DifferentiableAt ℝ g x) : covariantDeriv e (0 : Connection ℝ) (F ∘ g) x = deriv F (g x) • covariantDeriv e (0 : Connection ℝ) g x := by
  have H := (hF.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt).fderiv
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, H]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem continuous_radius [Fact CoverCoordinateDeckProperties] [T2Space X] : Continuous T.radius := by
  rw [continuous_iff_lower_upperSemicontinuous, lowerSemicontinuous_iff_isOpen_preimage,
    upperSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro r
    by_cases hr : r < ρ
    · have : T.radius ⁻¹' Ioi r = {p | T.radius p ≤ r}ᶜ := by ext p; simp [not_le]
      rw [this]
      exact (isClosed_setOf_radius_le T hr).isOpen_compl
    · have : T.radius ⁻¹' Ioi r = ∅ := by
        ext p
        simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        linarith [radius_le T p]
      rw [this]
      exact isOpen_empty
  · intro r
    by_cases hr : r ≤ ρ
    · have : T.radius ⁻¹' Iio r = {p | T.radius p < r} := rfl
      rw [this, setOf_radius_lt_eq_image_tube T hr]
      exact isOpen_coveringMap_image T (fun x hx => show threeHalvesRadius x < ρ from lt_of_lt_of_le (show threeHalvesRadius x < r from hx) hr) (isOpen_tube r)
    · have : T.radius ⁻¹' Iio r = univ := by
        ext p
        simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
        linarith [radius_le T p]
      rw [this]
      exact isOpen_univ

end
end TubeCoveringTopology
end MonopoleEquations
