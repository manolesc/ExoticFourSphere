import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PolarCellCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

lemma tubeGluing_fst_eq_middle {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' fl W a b) : a.1.1 = .middle ∧ b.1.1 = .middle := ⟨h.1, h.2.1⟩

lemma pairGluingSymm_fst_eq_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  unfold GluingData.PairGluingSymm GluingData.PairGluing at h
  rcases h with (h | h) | (h | h)
  · exact tubeGluing_fst_eq_middle h
  · exact tubeGluing_fst_eq_middle h
  · exact (tubeGluing_fst_eq_middle h).symm
  · exact (tubeGluing_fst_eq_middle h).symm

lemma foldGluing_fst_eq_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  unfold GluingData.FoldGluing at h
  rcases h with h | h | h | h <;> exact tubeGluing_fst_eq_middle h

lemma eq_of_relAfterWalls_of_left_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (h : g.RelAfterWalls a b) : b = a := by
  rcases h with ⟨_, h⟩ | ⟨a', b', ⟨_, h1⟩, hp, _⟩
  · exact h.symm
  · subst h1; exact absurd (pairGluingSymm_fst_eq_middle hp).1 ha

lemma eq_of_relAfterWalls_of_right_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (hb : b.1.1 ≠ .middle) (h : g.RelAfterWalls a b) : a = b := by
  rcases h with ⟨_, h⟩ | ⟨a', b', _, hp, ⟨_, h2⟩⟩
  · exact h
  · subst h2; exact absurd (pairGluingSymm_fst_eq_middle hp).2 hb

lemma eq_of_relAfterFolds_of_left_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (h : g.RelAfterFolds a b) : b = a := by
  rcases h with h | ⟨a', b', h1, hp, _⟩
  · exact eq_of_relAfterWalls_of_left_ne_middle ha h
  · have e := eq_of_relAfterWalls_of_left_ne_middle ha h1; subst e; exact absurd (foldGluing_fst_eq_middle hp).1 ha

lemma eq_of_relAfterFolds_of_right_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (hb : b.1.1 ≠ .middle) (h : g.RelAfterFolds a b) : a = b := by
  rcases h with h | ⟨a', b', _, hp, h2⟩
  · exact eq_of_relAfterWalls_of_right_ne_middle hb h
  · have e := eq_of_relAfterWalls_of_right_ne_middle hb h2; subst e; exact absurd (foldGluing_fst_eq_middle hp).2 hb

lemma eq_of_relAfterSectors_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 ≠ .middle) (hb : b.1.1 ≠ .middle) (h : g.RelAfterSectors a b) : a = b := by
  rcases h with h | ⟨a', b', h1, hp, h2⟩
  · exact (eq_of_relAfterFolds_of_left_ne_middle ha h).symm
  · have e1 := eq_of_relAfterFolds_of_left_ne_middle ha h1
    have e2 := eq_of_relAfterFolds_of_right_ne_middle hb h2
    subst e1; subst e2
    rcases hp with ⟨i, hM, _⟩ | ⟨i, hM, _⟩
    · exact absurd hM ha
    · exact absurd hM hb

lemma pieceDomain_eq_endDomain_of_ne_middle (g : GluingData) {K : GluingPiece} (hK : K ≠ .middle) (b : Bool) : g.pieceDomain (K, b) = g.endDomain := by
  cases K
  · exact absurd rfl hK
  · rfl
  · rfl

lemma endPiece_ne_middle (i : Fin 2) : ![GluingPiece.firstEnd, GluingPiece.secondEnd] i ≠ .middle := by fin_cases i <;> simp

def polarCellMap (y : CircleProdCircle × (ℝ × ℝ)) : ComplexTwoSpace := polarPoint y.2 y.1.1 y.1.2

def nonzeroCoordsSet : Set ComplexTwoSpace := {u | u.1 ≠ 0 ∧ u.2 ≠ 0}

lemma isOpen_nonzeroCoordsSet : IsOpen nonzeroCoordsSet :=
  (isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_compl_singleton.preimage continuous_snd)

def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ((‖z‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hz])⟩

def polarCellInv (u : nonzeroCoordsSet) : CircleProdCircle × (ℝ × ℝ) :=
  ((unitCircleOfNeZero u.1.1 u.2.1, unitCircleOfNeZero u.1.2 u.2.2), (Real.log ‖u.1.1‖, Real.log ‖u.1.2‖))

lemma continuous_polarCellInv : Continuous polarCellInv := by
  have c1 : Continuous fun u : nonzeroCoordsSet => u.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun u : nonzeroCoordsSet => u.1.2 := continuous_snd.comp continuous_subtype_val
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_)
  · exact Continuous.subtype_mk (c1.div (Complex.continuous_ofReal.comp (continuous_norm.comp c1))
      (fun u => by simpa using u.2.1)) _
  · exact Continuous.subtype_mk (c2.div (Complex.continuous_ofReal.comp (continuous_norm.comp c2))
      (fun u => by simpa using u.2.2)) _
  · exact (continuous_norm.comp c1).log (fun u => norm_ne_zero_iff.2 u.2.1)
  · exact (continuous_norm.comp c2).log (fun u => norm_ne_zero_iff.2 u.2.2)

lemma continuous_polarCellMap : Continuous polarCellMap := by
  unfold polarCellMap polarPoint
  have hc : Continuous fun c : Circle => (c : ℂ) := continuous_subtype_val
  refine Continuous.prodMk ?_ ?_
  · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.comp continuous_snd))).mul (hc.comp (continuous_fst.comp continuous_fst))
  · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_snd.comp continuous_snd))).mul (hc.comp (continuous_snd.comp continuous_fst))

lemma norm_exp_mul_circle (r : ℝ) (c : Circle) : ‖((Real.exp r : ℝ) : ℂ) * (c : ℂ)‖ = Real.exp r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos r)]

lemma exp_mul_circle_ne_zero (r : ℝ) (c : Circle) : ((Real.exp r : ℝ) : ℂ) * (c : ℂ) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne') (Circle.coe_ne_zero c)

lemma polarCellMap_mem_nonzeroCoordsSet (y : CircleProdCircle × (ℝ × ℝ)) : polarCellMap y ∈ nonzeroCoordsSet := ⟨exp_mul_circle_ne_zero _ _, exp_mul_circle_ne_zero _ _⟩

lemma unitCircleOfNeZero_exp_mul (r : ℝ) (c : Circle) (h : ((Real.exp r : ℝ) : ℂ) * (c : ℂ) ≠ 0) :
    unitCircleOfNeZero (((Real.exp r : ℝ) : ℂ) * (c : ℂ)) h = c := by
  apply Circle.coe_injective
  show ((Real.exp r : ℝ) : ℂ) * (c : ℂ) / ((‖((Real.exp r : ℝ) : ℂ) * (c : ℂ)‖ : ℝ) : ℂ) = c
  rw [norm_exp_mul_circle]
  field_simp

lemma polarCellInv_polarCellMap (y : CircleProdCircle × (ℝ × ℝ)) : polarCellInv ⟨polarCellMap y, polarCellMap_mem_nonzeroCoordsSet y⟩ = y := by
  obtain ⟨⟨a, b⟩, r⟩ := y
  simp only [polarCellInv, polarCellMap, polarPoint, unitCircleOfNeZero_exp_mul, norm_exp_mul_circle, Real.log_exp]

lemma polarCellMap_polarCellInv (u : nonzeroCoordsSet) : polarCellMap (polarCellInv u) = u.1 := by
  obtain ⟨⟨a, b⟩, ha, hb⟩ := u
  simp only [polarCellMap, polarPoint, polarCellInv, unitCircleOfNeZero]
  refine Prod.ext ?_ ?_
  · show ((Real.exp (Real.log ‖a‖) : ℝ) : ℂ) * (a / ((‖a‖ : ℝ) : ℂ)) = a
    rw [Real.exp_log (norm_pos_iff.2 ha)]
    have : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by simpa using ha
    field_simp
  · show ((Real.exp (Real.log ‖b‖) : ℝ) : ℂ) * (b / ((‖b‖ : ℝ) : ℂ)) = b
    rw [Real.exp_log (norm_pos_iff.2 hb)]
    have : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by simpa using hb
    field_simp

lemma polarCellMap_injective : Function.Injective polarCellMap := by
  intro y y' h
  calc y = polarCellInv ⟨polarCellMap y, polarCellMap_mem_nonzeroCoordsSet y⟩ := (polarCellInv_polarCellMap y).symm
    _ = polarCellInv ⟨polarCellMap y', polarCellMap_mem_nonzeroCoordsSet y'⟩ := by congr 1; exact Subtype.ext h
    _ = y' := polarCellInv_polarCellMap y'

lemma isOpen_image_polarCellMap {O : Set (CircleProdCircle × (ℝ × ℝ))} (hO : IsOpen O) : IsOpen (polarCellMap '' O) := by
  have e : polarCellMap '' O = Subtype.val '' (polarCellInv ⁻¹' O) := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨polarCellMap y, polarCellMap_mem_nonzeroCoordsSet y⟩, by simpa [Set.mem_preimage, polarCellInv_polarCellMap] using hy, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨polarCellInv u, hu, polarCellMap_polarCellInv u⟩
  rw [e]
  exact isOpen_nonzeroCoordsSet.isOpenMap_subtype_val _ (hO.preimage continuous_polarCellInv)

lemma polarPoint_logNorm_arg {u : ComplexTwoSpace} (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    polarPoint (logNorm u.1, logNorm u.2) (Circle.exp (arg u.1)) (Circle.exp (arg u.2)) = u := by
  refine Prod.ext ?_ ?_ <;> simp only [polarPoint, logNorm, Circle.coe_exp]
  · rw [Real.exp_log (norm_pos_iff.2 h1), Complex.norm_mul_exp_arg_mul_I]
  · rw [Real.exp_log (norm_pos_iff.2 h2), Complex.norm_mul_exp_arg_mul_I]

end MonopoleEquations.PolarCellCoordinates
