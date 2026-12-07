import MonopoleEquations.ThinTubeGluing.LinearizedEquationRemainder
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SliceEquationEstimates
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem norm_iteratedFDeriv_two_le_add_of_sub {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F F₀ : E → G} {p : E} {θ C₀ : ℝ} (h1 : ContDiffAt ℝ 2 F p) (h2 : ContDiffAt ℝ 2 F₀ p)
    (hr : ‖iteratedFDeriv ℝ 2 (fun q => F q - F₀ q) p‖ ≤ θ) (h0 : ‖iteratedFDeriv ℝ 2 F₀ p‖ ≤ C₀) :
    ‖iteratedFDeriv ℝ 2 F p‖ ≤ C₀ + θ := by
  have hd := iteratedFDeriv_sub_apply (i := 2) h1 h2
  have e : (fun q => F q - F₀ q) = F - F₀ := rfl
  rw [e, hd] at hr
  calc ‖iteratedFDeriv ℝ 2 F p‖
      = ‖(iteratedFDeriv ℝ 2 F p - iteratedFDeriv ℝ 2 F₀ p) + iteratedFDeriv ℝ 2 F₀ p‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖iteratedFDeriv ℝ 2 F p - iteratedFDeriv ℝ 2 F₀ p‖ + ‖iteratedFDeriv ℝ 2 F₀ p‖ := norm_add_le _ _
    _ ≤ θ + C₀ := add_le_add hr h0
    _ = C₀ + θ := add_comm _ _

theorem normalizedIntegral_mono_of_le_on_fundamentalCell (hPB : NormalizedIntegralProperties) (hCA : CoverCoordinateDeckProperties) {L : DeckLattice} {ρ J : ℝ} (hJ : J < ρ) {u u' : RealFourSpace → ℝ}
    (hu : ContinuousOn u (tube ρ)) (hu0 : ∀ x ∈ tube ρ, 0 ≤ u x) (hu' : ContinuousOn u' (tube ρ))
    (hu'0 : ∀ x ∈ tube ρ, 0 ≤ u' x) (hle : ∀ x ∈ L.fundamentalCell, threeHalvesRadius x < J → u x ≤ u' x) :
    L.normalizedIntegral 0 J u ≤ L.normalizedIntegral 0 J u' := by
  obtain ⟨-, hvol, -, hsRc, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hCA
  obtain ⟨harea, -, -, -, -, -, -, -, hmeas, -⟩ := hL L
  have i1 := (hPB L ρ u hu hu0 0 J hJ).2.1
  have i2 := (hPB L ρ u' hu' hu'0 0 J hJ).2.1
  unfold DeckLattice.normalizedIntegral
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 harea.le)
  refine setIntegral_mono_on i1 i2 (hmeas.inter ((measurableSet_le measurable_const hsRc.measurable).inter
    (measurableSet_lt hsRc.measurable measurable_const))) ?_
  intro x hx
  exact mul_le_mul_of_nonneg_right (hle x hx.1 hx.2.2) (hvol x).2.le

theorem normalizedIntegral_const_mul {L : DeckLattice} {a b c : ℝ} (u : RealFourSpace → ℝ) : L.normalizedIntegral a b (fun x => c * u x) = c * L.normalizedIntegral a b u := by
  unfold DeckLattice.normalizedIntegral
  simp_rw [mul_assoc]
  rw [integral_const_mul]; ring

end SliceEquationEstimates
end MonopoleEquations
