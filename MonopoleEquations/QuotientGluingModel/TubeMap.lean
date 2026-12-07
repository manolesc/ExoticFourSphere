import MonopoleEquations.QuotientGluingModel.CoverCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusTubeCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData} (C : FixedCurveCollar g)

def circleArg (c : Circle) : ℝ := Complex.arg (c : ℂ)
theorem circleExp_circleArg (c : Circle) : Circle.exp (circleArg c) = c := Circle.exp_arg c

def tubeMap {X : Type} (e : LabeledPiece → ComplexTwoSpace → X) (p : CircleProdCircle × ℂ) : X :=
  open Classical in
  if h : ∃ a, g.HasCoverCoords (C.coverCoords p.1.1 (circleArg p.1.2) p.2) a then e h.choose.1 h.choose.2 else e (.middle, true) 0

theorem heightUnit_pos (hA : g.CutoffProfileProperties) : 0 < g.heightUnit := by
  have := hA.depth_ge
  unfold GluingData.heightUnit; linarith

theorem heightFunction_zero : C.heightFunction 0 = 0 := by
  have := C.height_neg 0
  rw [neg_zero] at this; linarith

theorem strictMonoOn_heightFunction : StrictMonoOn C.heightFunction (Ioo (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1) C.contDiffOn_height.continuousOn fun x hx => ?_
  rw [interior_Ioo] at hx
  exact C.deriv_height_pos x (abs_lt.2 ⟨hx.1, hx.2⟩)

theorem collarMap_add_int_mul_two_pi (θ n : ℝ) (hn : |n| < 1) (m : ℤ) :
    C.collarMap (θ + m * (2 * π), n) = C.collarMap (θ, n) + g.torusLattice (-m) (2 * m) := by
  induction m using Int.induction_on with
  | zero => simp [GluingData.torusLattice]
  | succ i ih =>
    have h1 := C.map_add_two_pi (θ + ((i : ℤ) : ℝ) * (2 * π)) n hn
    have e1 : θ + (((i : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = θ + ((i : ℤ) : ℝ) * (2 * π) + 2 * π := by
      push_cast; ring
    rw [e1, h1, ih]; simp only [GluingData.torusLattice]; push_cast; ring
  | pred i ih =>
    have h1 := C.map_add_two_pi (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) n hn
    have e1 : θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + ((-(i : ℤ) : ℤ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [e1, ih] at h1
    have h2 : C.collarMap (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π), n) =
        C.collarMap (θ, n) + g.torusLattice (-(-(i : ℤ))) (2 * -(i : ℤ)) - g.torusLattice (-1) 2 := by
      rw [h1]; ring
    rw [h2]; simp only [GluingData.torusLattice]; push_cast; ring

theorem mem_pieceDomain_of_hasCoverCoords {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (hZ : g.CoverCoordsProperties) (h : g.HasCoverCoords y a) : a.2 ∈ g.pieceDomain a.1 := by
  have hm := (hZ.mem_middleDomain y a h).1
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact hm

theorem relAfterSectors_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : g.RelAfterSectors a b := Or.inl h
theorem relAfterSectors_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterSectors a b := Or.inl (Or.inl h)

theorem exists_hasCoverCoords_coverCoords (hA : g.CutoffProfileProperties) (hZ : g.CoverCoordsProperties) (t₁ : Circle) (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ a, g.HasCoverCoords (C.coverCoords t₁ θ z) a := by
  have hn : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have hi : |z.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  refine hZ.exists_of_mem_cuspComplement _ ?_ ?_ (C.map_mem_awayFromCusps θ z.re hn)
  · exact mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero t₁)
  · have hr := heightUnit_pos hA
    have hl : logNorm (C.coverCoords t₁ θ z).1 = C.heightFunction z.im := by
      simp [FixedCurveCollar.coverCoords, logNorm, Circle.norm_coe]
    rw [GluingData.scaledLogNorm, hl, abs_div, abs_of_pos hr, div_lt_one hr]
    exact C.abs_height_lt_heightUnit _ hi

theorem hasCoverCoords_coverCoords_of_exp_eq (hZ : g.CoverCoordsProperties) {t₁ : Circle} {θ θ' : ℝ} {z : ℂ} {a : LabeledPiece × ComplexTwoSpace}
    (hθ : Circle.exp θ = Circle.exp θ') (hz : ‖z‖ < 1) (h : g.HasCoverCoords (C.coverCoords t₁ θ z) a) :
    g.HasCoverCoords (C.coverCoords t₁ θ' z) a := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθ
  have hn : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have e : C.coverCoords t₁ θ' z = ((C.coverCoords t₁ θ z).1, (C.coverCoords t₁ θ z).2 + g.torusLattice (-(-m)) (2 * (-m))) := by
    have : θ' = θ + ((-m : ℤ) : ℝ) * (2 * π) := by rw [hm]; push_cast; ring
    simp only [FixedCurveCollar.coverCoords]; rw [this, collarMap_add_int_mul_two_pi C θ z.re hn (-m)]
  rw [e]; exact hZ.add_torusLattice _ a _ _ h

theorem tubeMap_eq_of_hasCoverCoords {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {e : LabeledPiece → ComplexTwoSpace → X}
    (hZ : g.CoverCoordsProperties) (hP : IsQuotientPresentation g.pieceDomain g.RelAfterSectors e) {t₁ : Circle} {θ : ℝ} {z : ℂ}
    {a : LabeledPiece × ComplexTwoSpace} (hz : ‖z‖ < 1) (h : g.HasCoverCoords (C.coverCoords t₁ θ z) a) :
    tubeMap C e ((t₁, Circle.exp θ), z) = e a.1 a.2 := by
  unfold tubeMap
  dsimp only
  have hx : g.HasCoverCoords (C.coverCoords t₁ (circleArg (Circle.exp θ)) z) a := hasCoverCoords_coverCoords_of_exp_eq C hZ (circleExp_circleArg _).symm hz h
  have hex : ∃ a, g.HasCoverCoords (C.coverCoords t₁ (circleArg (Circle.exp θ)) z) a := ⟨a, hx⟩
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have hR := relAfterSectors_of_relAfterWalls (hZ.relAfterWalls _ _ _ hc hx)
  exact (hP.eq_iff_rel _ _ _ (mem_pieceDomain_of_hasCoverCoords hZ hc) _ (mem_pieceDomain_of_hasCoverCoords hZ hx)).2 hR

end MonopoleEquations.TorusTubeCoordinates
