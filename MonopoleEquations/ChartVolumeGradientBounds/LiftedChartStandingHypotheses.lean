import MonopoleEquations.ChartVolumeGradientBounds.ArsinhTanHalfDerivBound
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.LiftedChartDomain
open MonopoleEquations.BubbleGluing

structure StandingHypotheses (a : DeformationData) (C₁ : ℝ) : Prop where
  admissible : a.IsAdmissible C₁
  oscillation_bound : SmallOscillationOnCharts a
  schedule_properties : ScheduleProperties a
  geometric_chart_properties : DepthMapProperties a
  tube_properties : CollarTubeProperties a
  handle_properties : CollarHeightSpec
  one_le_mul_sqrt_depth : 1 ≤ a.constantData.kappa * √a.depth
  sixteenthRoot_le_depth_div : sixteenthRoot a.depth ≤ a.depth / 10 ^ 7
  lengthOffset_add_sixteenthRoot_le : a.lengthOffset + 7 / 5 * sixteenthRoot a.depth ≤ a.depth / 10 ^ 7
  lengthOffset_le_sixteenthRoot : a.lengthOffset ≤ sixteenthRoot a.depth
  thousand_mul_lengthOffset_le_depth : 1000 * a.lengthOffset ≤ a.depth

variable {a : DeformationData} {C₁ : ℝ}

theorem StandingHypotheses.one_le_lengthOffset (h : StandingHypotheses a C₁) : 1 ≤ a.lengthOffset := h.admissible.constant_bounds.2.2.2.2.2.2.2.1

theorem geometricChart_spec (h : StandingHypotheses a C₁) (s : ℝ) (x : RealFourSpace) (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x ∧ (∀ x', secondComplexCoordinate x' = secondComplexCoordinate x → (x 0 < x' 0 ↔ a.pathGeometricChart s x 0 < a.pathGeometricChart s x' 0)) ∧
    (∀ x', IsDeckRelated a.constantData.gluing x x' → a.pathGeometricChart s x' = a.pathGeometricChart s x + (x' - x)) ∧
    a.constantData.fullWidth ≤ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 → BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) ∧
    (|x 0 / a.constantData.fullWidth| ≤ 1 / 2 - 1 / 10 ^ 5 →
      a.constantData.shiftedHeight (a.pathGeometricChart s x) = a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) * (1 / 2 - x 0 / a.constantData.fullWidth)) := by
  have hκ : a.constantData.kappa ≤ 1 / 10 ^ 6 := le_trans h.admissible.constant_bounds.2.2.2.2.2.2.2.2.2 (by norm_num)
  obtain ⟨-, -, hd⟩ := h.admissible.depth_estimate a.stepFunctions a.constantData.kappa h.one_le_mul_sqrt_depth hκ
  obtain ⟨-, hd⟩ := hd (a.constantData.widthExponent (DeformationData.widthParameter s)) (h.schedule_properties.2.2.2.2.2.2.2.2.2 s).1
  obtain ⟨h1, -, -, h4, h5, h6, h7, h8⟩ := hd x hx
  have hah : BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x := by
    simp [BubblingData.height, DeformationData.pathGeometricChart, geometricChart, DeformationData.lengthOffset]
  have hbe : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := congrArg a.constantData.baseData.depth h1
  have hMM : a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) =
      widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) := by
    unfold BubblingData.widthAt; rw [hbe]; rfl
  refine ⟨h1, h4, h5, ?_, ?_, ?_⟩
  · rw [hMM]; exact h6
  · intro hl; rw [hah, h7 (Or.inl hl)]
  · intro hl
    have := h8 hl
    unfold BubblingData.shiftedHeight; rw [hah, hbe, hMM]; exact this

theorem baseDepth_eq_of_secondComplexCoord_eq (a : DeformationData) {y y' : RealFourSpace} (h : secondComplexCoordinate y = secondComplexCoordinate y') : a.constantData.baseDepth y = a.constantData.baseDepth y' := congrArg a.constantData.baseData.depth h
theorem widthAt_eq_of_secondComplexCoord_eq (a : DeformationData) (p : ℝ) {y y' : RealFourSpace} (h : secondComplexCoordinate y = secondComplexCoordinate y') : a.constantData.widthAt p y = a.constantData.widthAt p y' := by
  unfold BubblingData.widthAt; rw [baseDepth_eq_of_secondComplexCoord_eq a h]

theorem isBoundedGeometryChart_oscillation_bounds (h : StandingHypotheses a C₁) {p : ℝ} {sg : ℝ → ℝ} {x₀ : RealFourSpace} {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
    (hq : IsBoundedGeometryChart a.constantData p sg x₀ a.constant a.boundConstant kv φ e') {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    0 < BubblingData.height (φ ξ) ∧ 0 < BubblingData.height x₀ ∧ BubblingData.height (φ ξ) ≤ (1 + 2 / 10 ^ 6) * BubblingData.height x₀ ∧
    BubblingData.height x₀ ≤ (1 + 2 / 10 ^ 6) * BubblingData.height (φ ξ) ∧
    a.lengthOffset + a.constantData.baseDepth (φ ξ) ≤ (1 + 2 / 10 ^ 6) * (a.lengthOffset + a.constantData.baseDepth x₀) ∧ 0 < a.constantData.widthAt p (φ ξ) ∧ 0 < a.constantData.widthAt p x₀ ∧
    a.constantData.widthAt p x₀ ≤ (1 + 2 / 10 ^ 6) * a.constantData.widthAt p (φ ξ) ∧ a.constantData.widthAt p (φ ξ) ≤ (1 + 2 / 10 ^ 6) * a.constantData.widthAt p x₀ ∧
    secondComplexCoordinate (φ ξ) ∈ a.constantData.gluing.cuspComplement := by
  obtain ⟨o1, o2, o3, -, o5, o6⟩ := h.oscillation_bound p sg x₀ kv φ e' hq ξ hξ
  obtain ⟨-, q2, q3, -, q5, -⟩ := h.oscillation_bound p sg x₀ kv φ e' hq 0 (mem_ball_self one_pos)
  rw [hq.1] at q2 q3 q5
  have l0 : |Real.log (BubblingData.height (φ ξ)) - Real.log (BubblingData.height x₀)| ≤ 1 / 10 ^ 6 := o1 0
  have l1 : |Real.log (a.lengthOffset + a.constantData.baseDepth (φ ξ)) - Real.log (a.lengthOffset + a.constantData.baseDepth x₀)| ≤ 1 / 10 ^ 6 := o1 1
  have l3 : |Real.log (a.constantData.widthAt p (φ ξ)) - Real.log (a.constantData.widthAt p x₀)| ≤ 1 / 10 ^ 6 := o1 3
  exact ⟨o2, q2, (le_one_add_mul_of_abs_log_sub_log_le o2 q2 l0).1, (le_one_add_mul_of_abs_log_sub_log_le o2 q2 l0).2, (le_one_add_mul_of_abs_log_sub_log_le o3 q3 l1).1, o5, q5,
    (le_one_add_mul_of_abs_log_sub_log_le o5 q5 l3).2, (le_one_add_mul_of_abs_log_sub_log_le o5 q5 l3).1, o6⟩

theorem mem_chartCuspComplement_of_mem_innerRegion {x : RealFourSpace} (hx : x ∈ a.innerRegion) : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
theorem mem_domainAwayFromTube_of_mem_innerRegion (h : StandingHypotheses a C₁) {x : RealFourSpace} (hx : x ∈ a.innerRegion) : x ∈ a.domainAwayFromTube := (h.admissible.domain_estimate a.collar h.admissible.isAdaptedExtendedCollar).2.1 hx

theorem two_mul_lengthOffset_le_fullWidth (h : StandingHypotheses a C₁) : 2 * a.lengthOffset ≤ a.constantData.fullWidth ∧ 0 < a.constantData.fullWidth := by
  have hA := h.one_le_lengthOffset
  have h5 := h.thousand_mul_lengthOffset_le_depth
  have : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl
  constructor <;> linarith

theorem shiftedHeight_le_widthAt_of_isBoundedGeometryChart (h : StandingHypotheses a C₁) {s : ℝ} {x : RealFourSpace} (hx : x ∈ a.innerRegion) {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
    (hq : IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e') {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    a.constantData.shiftedHeight (φ ξ) ≤ (1 / 2 + 1 / 10 ^ 5) * a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ) := by
  obtain ⟨-, -, o3, -, o5, o6, -, o8, -, -⟩ := isBoundedGeometryChart_oscillation_bounds h hq hξ
  have h1 := ((h.geometric_chart_properties s).2 x hx).2
  have h2 := (geometricChart_spec h s x (mem_chartCuspComplement_of_mem_innerRegion hx)).2.2.2.1
  have h3 := (two_mul_lengthOffset_le_fullWidth h).1
  unfold BubblingData.shiftedHeight at h1 ⊢
  linarith

section
variable (h : StandingHypotheses a C₁) {s : ℝ} {x : RealFourSpace} (hx : x ∈ a.innerRegion) {kv : Prop} {φ : RealFourSpace → RealFourSpace} {e' : Frame}
  (hq : IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e') {φ' : RealFourSpace → RealFourSpace}
  (hφ : ∀ ξ ∈ ball (0 : RealFourSpace) 1, φ' ξ ∈ chartCuspComplement a.constantData.gluing ∧ a.pathGeometricChart s (φ' ξ) = φ ξ) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1)
include h hx hq hφ hξ

theorem neg_collarHeight_lt_apply_zero : -collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) < φ' ξ 0 := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hZ, hΘ⟩ := hφ ξ hξ
  set x' := φ' ξ with hx'
  set x'' : RealFourSpace := WithLp.toLp 2 ![-collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2), x' 1, x' 2, x' 3] with hx''
  have hz : secondComplexCoordinate x'' = secondComplexCoordinate x' := by simp [secondComplexCoordinate, realFourSpaceToComplexPair, hx'']
  have h00 : x'' 0 = -collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) := by simp [hx'']
  have hZ'' : x'' ∈ chartCuspComplement a.constantData.gluing := by show secondComplexCoordinate x'' ∈ a.constantData.gluing.cuspComplement; rw [hz]; exact hZ
  obtain ⟨d1, -, -, -, -, -⟩ := geometricChart_spec h s x' hZ
  obtain ⟨e1, e2, -, -, -, e6⟩ := geometricChart_spec h s x'' hZ''
  have hzz : secondComplexCoordinate (a.pathGeometricChart s x'') = secondComplexCoordinate (a.pathGeometricChart s x') := by rw [d1, e1, hz]
  obtain ⟨hML2, hML⟩ := two_mul_lengthOffset_le_fullWidth h
  have hHH : collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) / a.constantData.fullWidth = TubeModelGeometry.arctanSinh (TubeModelGeometry.invTubeRadius / 2) / π := by
    have : collarHeight a.constantData.constants a.constantData.gluing.depth (TubeModelGeometry.invTubeRadius / 2) = a.constantData.fullWidth / π * TubeModelGeometry.arctanSinh (TubeModelGeometry.invTubeRadius / 2) := rfl
    rw [this]; field_simp
  have hab : |x'' 0 / a.constantData.fullWidth| ≤ 1 / 2 - 1 / 10 ^ 5 := by
    rw [h00, neg_div, abs_neg]
    exact ((h.handle_properties a.constantData.constants a.constantData.gluing.depth h.one_le_lengthOffset h.thousand_mul_lengthOffset_le_depth).2.1 (TubeModelGeometry.invTubeRadius / 2)).2.2.2.1 (by norm_num [TubeModelGeometry.invTubeRadius, abs_of_pos])
  have hX := e6 hab
  rw [h00, neg_div, hHH] at hX
  have hmono : BubblingData.height (a.pathGeometricChart s x'') ≤ BubblingData.height (a.pathGeometricChart s x') := by
    have := (e2 x' hz.symm).not.1 (by rw [h00]; exact not_lt.2 hcon)
    unfold BubblingData.height; linarith [not_lt.1 this]
  have hXM := shiftedHeight_le_widthAt_of_isBoundedGeometryChart h hx hq hξ
  rw [← hΘ] at hXM
  have hM : 0 < a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x') := by rw [hΘ]; exact (isBoundedGeometryChart_oscillation_bounds h hq hξ).2.2.2.2.2.1
  rw [widthAt_eq_of_secondComplexCoord_eq a _ hzz] at hX
  have hg : 1 / 10 ^ 5 < TubeModelGeometry.arctanSinh (TubeModelGeometry.invTubeRadius / 2) / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    have := lt_arctanSinh_invTubeRadius_div_two; have := Real.pi_le_four; linarith
  unfold BubblingData.shiftedHeight at hX hXM
  rw [baseDepth_eq_of_secondComplexCoord_eq a hzz] at hX
  nlinarith

theorem sixteenthRoot_lt_logConformalFactor : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing (φ' ξ) := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hZ, hΘ⟩ := hφ ξ hξ
  have d5 := (geometricChart_spec h s (φ' ξ) hZ).2.2.2.2.1 (hcon.trans h.sixteenthRoot_le_depth_div)
  rw [hΘ] at d5
  obtain ⟨-, -, -, o4, -⟩ := isBoundedGeometryChart_oscillation_bounds h hq hξ
  have hc : a.lengthOffset + 7 / 5 * sixteenthRoot a.depth ≤ BubblingData.height (a.pathGeometricChart s x) := by
    by_cases hc : BubblingData.height (a.pathGeometricChart s x) ≤ a.depth / 10 ^ 7
    · rw [((h.geometric_chart_properties s).1 x (mem_domainAwayFromTube_of_mem_innerRegion h hx)).2.2.2.1 (Or.inr hc)]
      have : 7 / 5 * sixteenthRoot a.constantData.gluing.depth ≤ logConformalFactor a.constantData.constants a.constantData.gluing x := hx.2.2.1
      have e : sixteenthRoot a.depth = sixteenthRoot a.constantData.gluing.depth := rfl
      linarith
    · have := h.lengthOffset_add_sixteenthRoot_le; linarith [not_le.1 hc]
  have h4 := h.lengthOffset_le_sixteenthRoot
  have hA := h.one_le_lengthOffset
  have e : sixteenthRoot a.depth = sixteenthRoot a.constantData.gluing.depth := rfl
  rw [e] at hc h4
  linarith

theorem mem_domainWithoutTube : φ' ξ ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := ⟨(hφ ξ hξ).1, neg_collarHeight_lt_apply_zero h hx hq hφ hξ, sixteenthRoot_lt_logConformalFactor h hx hq hφ hξ⟩

end

end MonopoleEquations.LiftedChartDomain
