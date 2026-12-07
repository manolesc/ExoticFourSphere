import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.RadialAndCylinderGauges.SymmetryGroupActionBasic
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace OpenBoxGaugeCover

def openBox (ρ : ℝ) : Set RealFourSpace := {x | |x 1| < 1 ∧ |x 3| < 1 ∧ threeHalvesRadius x < ρ}

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {U V : Set RealFourSpace} (h : IsSmoothUnitaryOn g U) (hVU : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨h.contDiffOn.mono hVU, fun x hx => h.mem_unitary x (hVU hx)⟩

theorem fieldGaugeTransform_congr_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (c : RealFourSpace → FieldSpace) {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g' c x := by
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem fieldGaugeTransform_congr_field (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c x = c' x) :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x := by
  simp only [fieldGaugeTransform, gaugeTransform, potentialPart, h]

theorem complexCoord_add_eq_of_apply_zero_two {x t : RealFourSpace} (h0 : t 0 = 0) (h2 : t 2 = 0) : planeComplexCoord (x + t) = planeComplexCoord x := by
  apply Complex.ext <;> simp [planeComplexCoord, h0, h2]

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem complexEmbedding_apply_one (u : ℂ) : complexEmbedding u 1 = 0 := by simp [complexEmbedding]
theorem complexEmbedding_apply_three (u : ℂ) : complexEmbedding u 3 = 0 := by simp [complexEmbedding]

theorem threeHalvesRadius_add_eq_of_apply_zero_two {x t : RealFourSpace} (h0 : t 0 = 0) (h2 : t 2 = 0) : threeHalvesRadius (x + t) = threeHalvesRadius x := by
  simp only [threeHalvesRadius, complexCoord_add_eq_of_apply_zero_two h0 h2]

theorem threeHalvesRadius_complexEmbedding_complexCoord (x : RealFourSpace) : threeHalvesRadius (complexEmbedding (planeComplexCoord x)) = threeHalvesRadius x := by
  simp only [threeHalvesRadius, complexCoord_complexEmbedding]

theorem orthonormalFrame_add_eq_of_apply_zero_two {x t : RealFourSpace} (h0 : t 0 = 0) (h2 : t 2 = 0) : branchedCoverMetric.orthonormalFrame (x + t) = branchedCoverMetric.orthonormalFrame x := by
  simp only [WarpedMetric.orthonormalFrame, complexCoord_add_eq_of_apply_zero_two h0 h2]

theorem fieldGaugeTransform_translate {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {x t : RealFourSpace} (h0 : t 0 = 0) (h2 : t 2 = 0) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun y => g (y + t)) (fun y => c (y + t)) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c (x + t) := by
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, Frame.basisVector, potentialPart, fderiv_comp_add_right, orthonormalFrame_add_eq_of_apply_zero_two h0 h2]

theorem pullback_add_eq_of_apply_zero_two (z : ℂ → FieldSpace) {x t : RealFourSpace} (h0 : t 0 = 0) (h2 : t 2 = 0) : pullback z (x + t) = pullback z x := by
  simp only [pullback, complexCoord_add_eq_of_apply_zero_two h0 h2]

theorem norm_fst_component_le (v : FieldSpace) : ‖v.fst‖ ≤ ‖v‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 v
  have : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖v.snd‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem norm_snd_component_le (v : FieldSpace) : ‖v.snd‖ ≤ ‖v‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 v
  have : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖v.fst‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem isOpen_openBox [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (openBox ρ) := by
  obtain ⟨-, -, -, hsR, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have h1 : Continuous fun x : RealFourSpace => x 1 := by fun_prop
  have h3 : Continuous fun x : RealFourSpace => x 3 := by fun_prop
  exact (isOpen_lt (continuous_abs.comp h1) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp h3) continuous_const).inter (isOpen_lt hsR continuous_const))

theorem convex_abs_apply_lt_one (i : Fin 4) : Convex ℝ {x : RealFourSpace | |x i| < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  have e : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [e]
  have h2 : |b * y i| ≤ b * 1 := by
    rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left hy.le hb
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have h1' : |a * x i| < a * 1 := by
      rw [abs_mul, abs_of_nonneg ha]; exact mul_lt_mul_of_pos_left hx ha'
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ < a * 1 + b * 1 := by linarith
      _ = 1 := by rw [mul_one, mul_one, hab]

theorem convex_openBox [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : Convex ℝ (openBox ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (convex_abs_apply_lt_one 1).inter ((convex_abs_apply_lt_one 3).inter (hTT ρ).2)

theorem openBox_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : openBox ρ ⊆ openBox ρ' := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le h⟩

theorem complexEmbedding_complexCoord_mem_openBox {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ openBox ρ) : complexEmbedding (planeComplexCoord x) ∈ openBox ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [complexEmbedding_apply_one]; simp
  · rw [complexEmbedding_apply_three]; simp
  · rw [threeHalvesRadius_complexEmbedding_complexCoord]; exact hx.2.2

theorem orthonormalFrame_isSmoothOn [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) : branchedCoverMetric.orthonormalFrame.IsSmoothOn U := by
  obtain ⟨h, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ⟨hU, h.contDiffOn.mono (subset_univ _), fun x _ => h.isInvertible x trivial⟩

end OpenBoxGaugeCover
end MonopoleEquations
