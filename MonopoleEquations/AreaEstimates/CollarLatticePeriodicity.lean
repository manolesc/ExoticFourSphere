import MonopoleEquations.AreaEstimates.GluingHypotheses
import MonopoleEquations.AreaEstimates.CollarStripIntegrals
open scoped ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

variable (P : LengthIndependentData)

lemma baseModulus_ge_two_thousand (hS : P.StandardHypotheses) : 2000 ≤ P.baseModulus := by
  have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hS.isAdmissible.twenty_le_initialDepth; have := hS.isAdmissible.one_le_lengthOffset; have := hS.isAdmissible.initialDepth_add_two_le_terminalDepth; linarith

lemma contDiff_complexCoordinate_and_injective (hS : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) :
    ContDiff ℝ ∞ (P.complexCoordinate τ B) ∧ Function.Injective (P.complexCoordinate τ B) := by
  obtain ⟨g, hg⟩ := hS.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hmem : (τ, B) ∈ P.admissibleParams := hB
  constructor
  · have h1 : ContDiffOn ℝ ∞ (fun y : ℂ => (((τ, B) : ℝ × ℝ), y)) univ := by fun_prop
    have := hg.contDiffOn_map.comp h1 (fun y _ => ⟨hmem, mem_univ _⟩)
    exact contDiffOn_univ.1 this
  · intro x y h
    have hx : g (τ, B) (P.complexCoordinate τ B x) = x := hg.left_inv (τ, B) hmem x
    have hy : g (τ, B) (P.complexCoordinate τ B y) = y := hg.left_inv (τ, B) hmem y
    calc x = g (τ, B) (P.complexCoordinate τ B x) := hx.symm
      _ = g (τ, B) (P.complexCoordinate τ B y) := by rw [h]
      _ = y := hy

lemma areaDensity_add_latticePoint (hS : P.StandardHypotheses) {t B : ℝ} (hB : P.baseBound ≤ B) (x : ℂ) (j k : ℤ) :
    P.areaDensity t 6 B (x + rectangularLatticePoint P.baseModulus j k) = P.areaDensity t 6 B x := by
  have hB' : P.baseBound - 1 < B := by linarith
  have hd : fderiv ℝ (P.complexCoordinate 6 B) (x + rectangularLatticePoint P.baseModulus j k) = fderiv ℝ (P.complexCoordinate 6 B) x := by
    have e : (fun y => P.complexCoordinate 6 B (y + rectangularLatticePoint P.baseModulus j k)) = fun y => P.complexCoordinate 6 B y + P.periodLatticePoint 6 B j k := by
      funext y; exact (hS.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 B hB' y j k).1
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := P.complexCoordinate 6 B) (x := x) (rectangularLatticePoint P.baseModulus j k)
    rw [e, fderiv_add_const] at h1
    exact h1.symm
  simp only [LengthIndependentData.areaDensity, hd, hS.densityProperties.density_add_latticePoint t 6 B hB' x j k]

lemma periodLatticePoint_re_im (hS : P.StandardHypotheses) (B : ℝ) (j k : ℤ) :
    (P.periodLatticePoint 6 B j k).re = (2 * j + k) * (P.halfBaseModulus + B) ∧
    (P.periodLatticePoint 6 B j k).im = 2 * π * k - (2 * j + k) * (4 * π / 3) := by
  have hl : P.rampedModulus 6 = P.baseModulus := (hS.coordinateFamilySpec.contDiff_rampedModulus.2 6).2.1 (by norm_num)
  have s2 : smoothStep (6 - 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have s4 : smoothStep (6 - 4) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have s5 : smoothStep (6 - 5) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [LengthIndependentData.periodLatticePoint, LengthIndependentData.rotationAngle, hl, s2, s4, s5, LengthIndependentData.halfBaseModulus]
  constructor <;> simp <;> ring

lemma angularTwist_nonneg_and_le_one (tw : TwistFunctions) (θ : ℝ) (h : |θ| ≤ π) : 0 ≤ tw.angularTwist θ ∧ tw.angularTwist θ ≤ 1 := by
  have h1 : tw.angularTwist (-π) = 0 := tw.angularTwist_eq_zero _ (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos])
  have h2 : tw.angularTwist π = 1 := by
    have := tw.angularTwist_add_two_pi (-π); rw [h1, show -π + 2 * π = π by ring] at this; linarith
  rw [abs_le] at h
  exact ⟨h1 ▸ tw.monotone_angularTwist h.1, h2 ▸ tw.monotone_angularTwist h.2⟩

lemma periodicCollarStretch_add_int_mul (s0 P0 s B u : ℝ) (hP : P0 ≠ 0) (j : ℤ) :
    periodicCollarStretch s0 P0 s 1 B (u + j * P0) = periodicCollarStretch s0 P0 s 1 B u + j * (P0 + B) := by
  have h1 : round ((u + j * P0) / P0) = round (u / P0) + j := by
    rw [show (u + j * P0) / P0 = u / P0 + j by field_simp]; exact round_add_intCast _ _
  have h2 : centeredRemainder P0 (u + j * P0) = centeredRemainder P0 u := by
    simp only [centeredRemainder, h1]; push_cast; ring
  simp only [periodicCollarStretch, h1, h2]; push_cast; ring

lemma periodicCollarStretch_zero (s0 P0 s B : ℝ) : periodicCollarStretch s0 P0 s 1 B 0 = 0 := by
  simp [periodicCollarStretch, collarStretch, centeredRemainder, TubeModelGeometry.arctanSinh]

lemma bound_of_mem_fundamentalRectangle (hA : TwoArtanhHalfProperties) (hl : 4 ≤ P.baseModulus) (x : ℂ) (hx : x ∈ fundamentalRectangle P.baseModulus) :
    |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π := by
  simp only [fundamentalRectangle, mem_ofPred_eq] at hx
  have h := hA.abs_re_le_abs_im_le_reduce P.baseModulus hl x
  have e : latticeReduce P.baseModulus x = x := by simp [latticeReduce, hx.1, hx.2, rectangularLatticePoint]
  rw [e] at h; exact ⟨h.1, h.2.1⟩

lemma add_latticePoint_mem_offPunctures_iff (hA : TwoArtanhHalfProperties) (hl : 4 ≤ P.baseModulus) (x : ℂ) (j k : ℤ) :
    x + rectangularLatticePoint P.baseModulus j k ∈ offPunctures P.baseModulus ↔ x ∈ offPunctures P.baseModulus := by
  simp only [offPunctures, mem_ofPred_eq, ((hA.abs_re_le_abs_im_le_reduce P.baseModulus hl x).2.2 j k).2.2.1]

end MonopoleEquations.CollarAreaBound
