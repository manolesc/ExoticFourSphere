import MonopoleEquations.QuotientGluingModel.TubeMapInjective
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusTubeCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData} (C : FixedCurveCollar g)

theorem isLocalDiffeomorphAt_tubeMap [Fact LocalDiffeomorphCriteria] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    {e : LabeledPiece → ComplexTwoSpace → X} (hA : g.CutoffProfileProperties) (hZ : g.CoverCoordsProperties) (hP : IsQuotientPresentation g.pieceDomain g.RelAfterSectors e)
    (hL : ∀ y a, g.HasCoverCoords y a → ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasCoverCoords y' (a.1, φ y'))
    (t : CircleProdCircle) {z : ℂ} (hz : ‖z‖ < 1) : IsLocalDiffeomorphAt modelWithCornersTorusComplex (𝓡 4) ∞ (tubeMap C e) (t, z) := by
  have hn : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hi : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  set x0 : (ℝ × ℝ) × ℂ := ((circleArg t.1, circleArg t.2), z) with hx0
  have hE : angleExp x0 = (t, z) := by simp [hx0, angleExp, circleExp_circleArg]
  obtain ⟨a, ha⟩ := exists_hasCoverCoords_coverCoords C hA hZ t.1 (circleArg t.2) hz
  obtain ⟨φ, hφ, hφ0, hev⟩ := hL _ a ha
  have hY : coverCoords C.heightFunction C.collarMap x0 = C.coverCoords t.1 (circleArg t.2) z := by simp [hx0, coverCoords, FixedCurveCollar.coverCoords, circleExp_circleArg]
  have hH : ∀ᶠ h in 𝓝 x0.2.im, ContDiffAt ℝ ∞ C.heightFunction h := by
    filter_upwards [Ioo_mem_nhds (abs_lt.1 hi).1 (abs_lt.1 hi).2] with h hh
    exact C.contDiffOn_height.contDiffAt (Ioo_mem_nhds hh.1 hh.2)
  have hYl : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) modelComplexTwoSpace ∞ (coverCoords C.heightFunction C.collarMap) x0 :=
    isLocalDiffeomorphAt_coverCoords hH (C.deriv_height_pos _ hi).ne' (C.isLocalDiffeomorphAt (circleArg t.2) z.re hn)
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) (𝓡 4) ∞ ((e a.1 ∘ φ) ∘ coverCoords C.heightFunction C.collarMap) x0 :=
    isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_comp (hP.isLocalDiffeomorphAt a.1 a.2 (mem_pieceDomain_of_hasCoverCoords hZ ha)) hφ hφ0) hYl hY
  have hc : ContinuousAt (coverCoords C.heightFunction C.collarMap) x0 := continuousAt_of_isLocalDiffeomorphAt hYl
  have h1 : ∀ᶠ u in 𝓝 x0, g.HasCoverCoords (coverCoords C.heightFunction C.collarMap u) (a.1, φ (coverCoords C.heightFunction C.collarMap u)) :=
    hc.eventually (by rw [hY]; exact hev)
  have h2 : ∀ᶠ u in 𝓝 x0, ‖u.2‖ < 1 :=
    (continuous_snd.norm).continuousAt.eventually (gt_mem_nhds (by simpa [hx0] using hz))
  have := isLocalDiffeomorphAt_left_of_comp (isLocalDiffeomorphAt_angleExp x0) hF (by
    filter_upwards [h1, h2] with u hu hu2
    exact tubeMap_eq_of_hasCoverCoords C hZ hP hu2 hu)
  rwa [hE] at this

end MonopoleEquations.TorusTubeCoordinates
