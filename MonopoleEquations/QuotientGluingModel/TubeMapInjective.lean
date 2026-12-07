import MonopoleEquations.QuotientGluingModel.TubeMap
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusTubeCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData} (C : FixedCurveCollar g)

theorem pieceDomain_swapLabel (i : LabeledPiece) : g.pieceDomain (swapLabel i) = g.pieceDomain i := by
  rcases i with ⟨p, b⟩; cases p <;> rfl

theorem coverCoords_neg (t₁ : Circle) (θ : ℝ) (z : ℂ) :
    C.coverCoords t₁ θ (-z) = ((conj (C.coverCoords t₁ θ z).1)⁻¹, C.collarMap (θ, -z.re)) := by
  simp only [FixedCurveCollar.coverCoords, neg_im, neg_re, C.height_neg]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [map_mul, conj_ofReal, mul_inv, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv,
    Real.exp_neg, ofReal_inv]

theorem apply_tubeMap_eq_tubeMap_neg {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {e : LabeledPiece → ComplexTwoSpace → X}
    (hA : g.CutoffProfileProperties) (hZ : g.CoverCoordsProperties) (hP : IsQuotientPresentation g.pieceDomain g.RelAfterSectors e)
    (hF : ∀ y a, g.HasCoverCoords y a → (∃ z', g.IsReflection y.2 z') ∧
      ∀ z', g.IsReflection y.2 z' → ∃ a', g.HasCoverCoords ((conj y.1)⁻¹, z') a' ∧ g.RelAfterFolds (swapLabel a.1, a.2) a')
    {τ : X → X} (hτ : ∀ i, ∀ u ∈ g.pieceDomain i, τ (e i u) = e (swapLabel i) u) (t : CircleProdCircle) {z : ℂ}
    (hz : ‖z‖ < 1) : τ (tubeMap C e (t, z)) = tubeMap C e (t, -z) := by
  have hn : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  obtain ⟨a, ha⟩ := exists_hasCoverCoords_coverCoords C hA hZ t.1 (circleArg t.2) hz
  have ht : t = (t.1, Circle.exp (circleArg t.2)) := by rw [circleExp_circleArg]
  rw [ht, tubeMap_eq_of_hasCoverCoords C hZ hP hz ha, hτ _ _ (mem_pieceDomain_of_hasCoverCoords hZ ha)]
  obtain ⟨a', ha', hR⟩ := (hF _ a ha).2 (C.collarMap (circleArg t.2, -z.re)) (C.reflection_map_neg _ _ hn)
  rw [← coverCoords_neg] at ha'
  rw [tubeMap_eq_of_hasCoverCoords C hZ hP (by rwa [norm_neg]) ha']
  exact (hP.eq_iff_rel _ _ _ (by rw [pieceDomain_swapLabel]; exact mem_pieceDomain_of_hasCoverCoords hZ ha) _ (mem_pieceDomain_of_hasCoverCoords hZ ha')).2 (relAfterSectors_of_relAfterFolds hR)

theorem continuousAt_collarMap_zero (θ : ℝ) : ContinuousAt (fun θ : ℝ => C.collarMap (θ, 0)) θ := by
  have h1 := continuousAt_of_isLocalDiffeomorphAt (C.isLocalDiffeomorphAt θ 0 (by simp))
  exact h1.comp (f := fun θ : ℝ => (θ, (0 : ℝ))) (continuous_id.prodMk continuous_const).continuousAt

theorem eq_of_isReflection_self_of_im_eq {w w' : ℂ} (hw : g.IsReflection w w) (hw' : g.IsReflection w' w') (him : w.im = w'.im) :
    w = w' := by
  have hS : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
  have h1 := hw.2
  have h2 := hw'.2
  rw [him] at h1
  have : g.areaCoord w.re = g.areaCoord w'.re := by linarith
  exact Complex.ext (hS.injective this) him

theorem exists_collarMap_eq_of_isReflection_self {w : ℂ} (hw : g.IsReflection w w) : ∃ θ, C.collarMap (θ, 0) = w := by
  set f : ℝ → ℝ := fun θ => (C.collarMap (θ, 0)).im with hfdef
  have hf : Continuous f := continuous_iff_continuousAt.2 fun θ =>
    Complex.continuous_im.continuousAt.comp (continuousAt_collarMap_zero C θ)
  have hfm : ∀ m : ℤ, f (m * (2 * π)) = f 0 + 4 * π * m := by
    intro m
    have := collarMap_add_int_mul_two_pi C 0 0 (by simp) m
    rw [zero_add] at this
    simp only [hfdef, this, GluingData.torusLattice, add_im]
    simp
    ring
  set n : ℕ := ⌈|w.im - f 0| / (4 * π)⌉₊
  have hn : |w.im - f 0| ≤ 4 * π * n := by
    have h1 := Nat.le_ceil (|w.im - f 0| / (4 * π))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hab : ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) ≤ ((n : ℤ) : ℝ) * (2 * π) := by
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [Real.pi_pos]
  have hmem : w.im ∈ Icc (f (((-(n : ℤ) : ℤ) : ℝ) * (2 * π))) (f (((n : ℤ) : ℝ) * (2 * π))) := by
    rw [hfm, hfm]
    push_cast
    constructor <;> linarith [abs_le.1 hn]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hab hf.continuousOn hmem
  refine ⟨θ, eq_of_isReflection_self_of_im_eq ?_ hw hθ⟩
  have := C.reflection_map_neg θ 0 (by simp)
  rwa [neg_zero] at this

theorem injOn_tubeMap {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {e : LabeledPiece → ComplexTwoSpace → X}
    (hA : g.CutoffProfileProperties) (hZ : g.CoverCoordsProperties) (hP : IsQuotientPresentation g.pieceDomain g.RelAfterSectors e)
    (hI : ∀ y y' a a', g.HasCoverCoords y a → g.HasCoverCoords y' a' → g.RelAfterSectors a a' →
      y'.1 = y.1 ∧ ∃ j k, y'.2 = y.2 + g.torusLattice j k) :
    InjOn (tubeMap C e) (univ ×ˢ ball 0 1) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩ ⟨t', z'⟩ ⟨-, hz'⟩ h
  rw [mem_ball_zero_iff] at hz hz'
  have hn : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hn' : |z'.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z') hz'
  have hi : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have hi' : |z'.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z') hz'
  obtain ⟨a, ha⟩ := exists_hasCoverCoords_coverCoords C hA hZ t.1 (circleArg t.2) hz
  obtain ⟨a', ha'⟩ := exists_hasCoverCoords_coverCoords C hA hZ t'.1 (circleArg t'.2) hz'
  have ht : t = (t.1, Circle.exp (circleArg t.2)) := by rw [circleExp_circleArg]
  have ht' : t' = (t'.1, Circle.exp (circleArg t'.2)) := by rw [circleExp_circleArg]
  have h' : tubeMap C e ((t.1, Circle.exp (circleArg t.2)), z) = tubeMap C e ((t'.1, Circle.exp (circleArg t'.2)), z') := by
    rw [← ht, ← ht']; exact h
  rw [tubeMap_eq_of_hasCoverCoords C hZ hP hz ha, tubeMap_eq_of_hasCoverCoords C hZ hP hz' ha'] at h'
  have hR := (hP.eq_iff_rel _ _ _ (mem_pieceDomain_of_hasCoverCoords hZ ha) _ (mem_pieceDomain_of_hasCoverCoords hZ ha')).1 h'
  obtain ⟨h1, j, k, h2⟩ := hI _ _ _ _ ha ha' hR
  obtain ⟨hre, m, hm⟩ := C.eq_of_collarMap_eq_add_torusLattice _ _ _ _ j k hn hn' h2
  simp only [FixedCurveCollar.coverCoords] at h1
  have hnorm := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hnorm
  have hH : C.heightFunction z'.im = C.heightFunction z.im := Real.exp_injective hnorm
  have him : z'.im = z.im :=
    (strictMonoOn_heightFunction C).injOn ⟨(abs_lt.1 hi').1, (abs_lt.1 hi').2⟩ ⟨(abs_lt.1 hi).1, (abs_lt.1 hi).2⟩ hH
  rw [hH] at h1
  have ht1 : (t'.1 : ℂ) = t.1 :=
    mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') h1
  have ht2 : t'.2 = t.2 := by
    rw [← circleExp_circleArg t.2, ← circleExp_circleArg t'.2, hm]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hz : z' = z := Complex.ext hre him
  rw [hz]
  exact Prod.ext (Prod.ext (Subtype.ext ht1.symm) ht2.symm) rfl

end MonopoleEquations.TorusTubeCoordinates
