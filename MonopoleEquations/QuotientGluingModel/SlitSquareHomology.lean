import MonopoleEquations.QuotientGluingModel.NeighborLogRadius
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Star

open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient MonopoleEquations.BubbleGluing

def openHalfPlane (c a b : ℝ) : Set (ℝ × ℝ) := {z | c < a * z.1 + b * z.2}

theorem convex_openHalfPlane (c a b : ℝ) : Convex ℝ (openHalfPlane c a b) := by
  have L3 : IsLinearMap ℝ (fun z : ℝ × ℝ => a * z.1 + b * z.2) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
     fun s x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  exact convex_halfSpace_gt L3 c

theorem hasFiniteHomology_neckConditions_inter_of_linear [Fact AlternatingRankSumBasicProperties] (D : TubeFace) (j : Fin 3) (l u : ℝ) (hl : -1 ≤ l) (hu : u ≤ 1) (hlu : l < u)
    (c a b : ℝ) (hiff : ∀ ρ ∈ Ioo l u, ∀ e, 0 < neighborLogRadius D j ρ e →
      ((isTorusEnd D j = false → 35 < ‖logCellCoords D j ρ e‖) ↔ c < a * ρ + b * e)) :
    HasFiniteHomology ↥(neckConditions D j ∩ Ioo l u ×ˢ Iio 90) := by
  obtain ⟨a1, b1, hlin⟩ := exists_neighborLogRadius_eq_linear D j
  have he : neckConditions D j ∩ Ioo l u ×ˢ Iio 90 =
      openHalfPlane l 1 0 ∩ openHalfPlane (-u) (-1) 0 ∩ openHalfPlane (-90) 0 (-1) ∩ openHalfPlane 0 a1 b1 ∩ openHalfPlane (-100) 0 1 ∩ openHalfPlane c a b := by
    ext z
    simp only [neckConditions, openHalfPlane, mem_inter_iff, mem_prod, mem_Ioo, mem_Iio, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, hhundred, hk⟩, ⟨h1, h2⟩, h3⟩
      have h0' := h0
      rw [hlin] at h0'
      exact ⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩,
        (hiff z.1 ⟨h1, h2⟩ z.2 h0).1 hk⟩
    · rintro ⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩
      have h0 : 0 < neighborLogRadius D j z.1 z.2 := by rw [hlin]; linarith
      have h1 : l < z.1 := by linarith
      have h2 : z.1 < u := by linarith
      exact ⟨⟨h0, by linarith, (hiff z.1 ⟨h1, h2⟩ z.2 h0).2 m6⟩, ⟨h1, h2⟩, by linarith⟩
  have hne : (neckConditions D j ∩ Ioo l u ×ˢ Iio 90).Nonempty := by
    refine ⟨((l + u) / 2, 89), mem_neckConditions_of_le D j (abs_lt.2 ⟨by linarith, by linarith⟩) 89 (by norm_num),
      ⟨by constructor <;> linarith, by norm_num⟩⟩
  have hc : Convex ℝ (neckConditions D j ∩ Ioo l u ×ˢ Iio 90) := by
    rw [he]
    exact ((((convex_openHalfPlane _ _ _).inter (convex_openHalfPlane _ _ _)).inter (convex_openHalfPlane _ _ _)).inter
      (convex_openHalfPlane _ _ _)).inter (convex_openHalfPlane _ _ _) |>.inter (convex_openHalfPlane _ _ _)
  have : ContractibleSpace ↥(neckConditions D j ∩ Ioo l u ×ˢ Iio 90) := hc.contractibleSpace hne
  obtain ⟨d, hd, -⟩ := (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.1 ↥(neckConditions D j ∩ Ioo l u ×ˢ Iio 90)
  exact ⟨d, hd⟩

def openSquare : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1
def squareSlitNonpos : Set (ℝ × ℝ) := {z | z ∈ openSquare ∧ ¬ (z.2 = 0 ∧ z.1 ≤ 0)}
def squareSlitNonneg : Set (ℝ × ℝ) := {z | z ∈ openSquare ∧ ¬ (z.2 = 0 ∧ 0 ≤ z.1)}

theorem isOpen_openSquare : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo

theorem isOpen_squareSlitNonpos : IsOpen squareSlitNonpos := by
  have : squareSlitNonpos = openSquare ∩ {z : ℝ × ℝ | z.2 = 0 ∧ z.1 ≤ 0}ᶜ := rfl
  rw [this]
  exact isOpen_openSquare.inter ((isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_fst continuous_const)).isOpen_compl

theorem isOpen_squareSlitNonneg : IsOpen squareSlitNonneg := by
  have : squareSlitNonneg = openSquare ∩ {z : ℝ × ℝ | z.2 = 0 ∧ 0 ≤ z.1}ᶜ := rfl
  rw [this]
  exact isOpen_openSquare.inter ((isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_const continuous_fst)).isOpen_compl

theorem mem_openSquare {z : ℝ × ℝ} : z ∈ openSquare ↔ -1 < z.1 ∧ z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 := by
  simp only [openSquare, mem_prod, mem_Ioo]; tauto

theorem starConvex_squareSlitNonpos : StarConvex ℝ ((1 / 2 : ℝ), (0 : ℝ)) squareSlitNonpos := by
  intro y hy a b ha hb hab
  obtain ⟨hs, hn⟩ := hy
  rw [mem_openSquare] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨mem_openSquare.2 ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rintro ⟨e1, e2⟩
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0; linarith
    · have : y.2 = 0 := by nlinarith
      have hy1 : 0 < y.1 := by
        by_contra hc; exact hn ⟨this, not_lt.1 hc⟩
      nlinarith

theorem starConvex_squareSlitNonneg : StarConvex ℝ ((-1 / 2 : ℝ), (0 : ℝ)) squareSlitNonneg := by
  intro y hy a b ha hb hab
  obtain ⟨hs, hn⟩ := hy
  rw [mem_openSquare] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨mem_openSquare.2 ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rintro ⟨e1, e2⟩
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0; linarith
    · have : y.2 = 0 := by nlinarith
      have hy1 : y.1 < 0 := by
        by_contra hc; exact hn ⟨this, not_lt.1 hc⟩
      nlinarith

theorem hasAlternatingRankSum_one_of_starConvex [Fact AlternatingRankSumBasicProperties] {s : Set (ℝ × ℝ)} {x : ℝ × ℝ} (h : StarConvex ℝ x s) (hx : x ∈ s) :
    HasAlternatingRankSum ↥s 1 := by
  have : ContractibleSpace ↥s := h.contractibleSpace ⟨x, hx⟩
  exact (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.1 ↥s

theorem hasFiniteHomology_openSquare_half [Fact AlternatingRankSumBasicProperties] (up : Bool) :
    HasFiniteHomology ↥{z : ℝ × ℝ | z ∈ openSquare ∧ (if up then 0 < z.2 else z.2 < 0)} := by
  have hc : Convex ℝ {z : ℝ × ℝ | z ∈ openSquare ∧ (if up then 0 < z.2 else z.2 < 0)} := by
    cases up
    · simp only [Bool.false_eq_true, if_false]
      exact (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1) |>.inter
        (convex_halfSpace_lt (f := fun z : ℝ × ℝ => z.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    · simp only [if_true]
      exact (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1) |>.inter
        (convex_halfSpace_gt (f := fun z : ℝ × ℝ => z.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have hne : ({z : ℝ × ℝ | z ∈ openSquare ∧ (if up then 0 < z.2 else z.2 < 0)}).Nonempty := by
    cases up
    · exact ⟨(0, -1 / 2), mem_openSquare.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    · exact ⟨(0, 1 / 2), mem_openSquare.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  have : ContractibleSpace ↥{z : ℝ × ℝ | z ∈ openSquare ∧ (if up then 0 < z.2 else z.2 < 0)} :=
    hc.contractibleSpace hne
  obtain ⟨d, hd, -⟩ := (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.1 ↥{z : ℝ × ℝ | z ∈ openSquare ∧ (if up then 0 < z.2 else z.2 < 0)}
  exact ⟨d, hd⟩

theorem hasFiniteHomology_openSquare_diff_origin [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] : HasFiniteHomology ↥(openSquare \ {((0 : ℝ), (0 : ℝ))}) := by
  have hAB : squareSlitNonpos ∩ squareSlitNonneg = {z : ℝ × ℝ | z ∈ openSquare ∧ (if true then 0 < z.2 else z.2 < 0)} ∪
      {z : ℝ × ℝ | z ∈ openSquare ∧ (if false then 0 < z.2 else z.2 < 0)} := by
    ext z
    simp only [squareSlitNonpos, squareSlitNonneg, mem_inter_iff, mem_union, mem_ofPred_eq, if_true, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨⟨hs, h1⟩, -, h2⟩
      rcases lt_trichotomy z.2 0 with h | h | h
      · exact Or.inr ⟨hs, h⟩
      · rcases le_total z.1 0 with h' | h'
        · exact absurd ⟨h, h'⟩ h1
        · exact absurd ⟨h, h'⟩ h2
      · exact Or.inl ⟨hs, h⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · exact ⟨⟨hs, fun e => by linarith [e.1]⟩, hs, fun e => by linarith [e.1]⟩
      · exact ⟨⟨hs, fun e => by linarith [e.1]⟩, hs, fun e => by linarith [e.1]⟩
  have hU : squareSlitNonpos ∪ squareSlitNonneg = openSquare \ {((0 : ℝ), (0 : ℝ))} := by
    ext z
    simp only [squareSlitNonpos, squareSlitNonneg, mem_union, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · refine ⟨hs, fun e => h ⟨by rw [e], by rw [e]⟩⟩
      · refine ⟨hs, fun e => h ⟨by rw [e], by rw [e]⟩⟩
    · rintro ⟨hs, h⟩
      by_cases h2 : z.2 = 0
      · rcases lt_or_gt_of_ne (show z.1 ≠ 0 from fun h1 => h (Prod.ext h1 h2)) with h1 | h1
        · exact Or.inr ⟨hs, fun e => by linarith [e.2]⟩
        · exact Or.inl ⟨hs, fun e => by linarith [e.2]⟩
      · exact Or.inl ⟨hs, fun e => h2 e.1⟩
  have hoT : IsOpen {z : ℝ × ℝ | z ∈ openSquare ∧ (if true then 0 < z.2 else z.2 < 0)} := by
    simp only [if_true]; exact isOpen_openSquare.inter (isOpen_lt continuous_const continuous_snd)
  have hoF : IsOpen {z : ℝ × ℝ | z ∈ openSquare ∧ (if false then 0 < z.2 else z.2 < 0)} := by
    simp only [Bool.false_eq_true, if_false]; exact isOpen_openSquare.inter (isOpen_lt continuous_snd continuous_const)
  have hd : Disjoint {z : ℝ × ℝ | z ∈ openSquare ∧ (if true then 0 < z.2 else z.2 < 0)}
      {z : ℝ × ℝ | z ∈ openSquare ∧ (if false then 0 < z.2 else z.2 < 0)} := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    linarith
  have fI : HasFiniteHomology ↥(squareSlitNonpos ∩ squareSlitNonneg) := by
    rw [hAB]; exact hasFiniteHomology_union_of_disjoint_isOpen hoT hoF hd (hasFiniteHomology_openSquare_half true) (hasFiniteHomology_openSquare_half false)
  obtain ⟨c, hc⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 _ fI
  have h1 := hasAlternatingRankSum_one_of_starConvex starConvex_squareSlitNonpos (by
    refine ⟨mem_openSquare.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩; norm_num)
  have h2 := hasAlternatingRankSum_one_of_starConvex starConvex_squareSlitNonneg (by
    refine ⟨mem_openSquare.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩; norm_num)
  obtain ⟨d, hd', -⟩ := ((Fact.out : AlternatingRankSumOpenUnionFormula) (ℝ × ℝ) squareSlitNonpos squareSlitNonneg isOpen_squareSlitNonpos isOpen_squareSlitNonneg).1 1 1 c h1 h2 hc
  rw [← hU]
  exact ⟨d, hd'⟩

def shear (σ : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1, z.2 + σ * z.1)
  invFun z := (z.1, z.2 - σ * z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shearedSquare (σ : ℝ) : Set (ℝ × ℝ) := {z | |z.1| < 1 ∧ |z.2 + σ * z.1| < 1}

theorem hasFiniteHomology_shearedSquare_diff_origin [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] (σ : ℝ) : HasFiniteHomology ↥(shearedSquare σ \ {((0 : ℝ), (0 : ℝ))}) := by
  have h : shear σ '' (shearedSquare σ \ {((0 : ℝ), (0 : ℝ))}) = openSquare \ {((0 : ℝ), (0 : ℝ))} := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, hz⟩, rfl⟩
      refine ⟨mem_openSquare.2 ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_lt.1 h2).1, (abs_lt.1 h2).2⟩, ?_⟩
      intro e
      simp only [shear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mem_singleton_iff, Prod.mk.injEq] at e
      apply hz
      simp only [mem_singleton_iff]
      exact Prod.ext e.1 (by rw [e.1, mul_zero, add_zero] at e; exact e.2)
    · rintro ⟨hs, hw⟩
      obtain ⟨a1, a2, a3, a4⟩ := mem_openSquare.1 hs
      refine ⟨(w.1, w.2 - σ * w.1), ⟨⟨abs_lt.2 ⟨a1, a2⟩, ?_⟩, ?_⟩, ?_⟩
      · show |w.2 - σ * w.1 + σ * w.1| < 1
        rw [sub_add_cancel]; exact abs_lt.2 ⟨a3, a4⟩
      · intro e
        simp only [mem_singleton_iff, Prod.mk.injEq] at e
        apply hw
        simp only [mem_singleton_iff]
        exact Prod.ext e.1 (by rw [e.1, mul_zero, sub_zero] at e; exact e.2)
      · show ((w.1, w.2 - σ * w.1 + σ * w.1) : ℝ × ℝ) = w
        rw [sub_add_cancel]
  exact hasFiniteHomology_of_homeomorph ((shear σ).image _).symm (hasFiniteHomology_congr_set h.symm hasFiniteHomology_openSquare_diff_origin)

theorem exists_neighborLogRadius_eq_add_mul_of_isTorusEnd (D : TubeFace) (j : Fin 3) (hJ : isTorusEnd D j = true) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ ∀ ρ e, neighborLogRadius D j ρ e = e + σ * ρ := by
  cases D <;> fin_cases j
  all_goals first
    | (simp [isTorusEnd] at hJ; done)
    | (refine ⟨0, by norm_num, fun ρ e => ?_⟩; simp [neighborLogRadius]; done)
    | (refine ⟨1, by norm_num, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)
    | (refine ⟨-1, by norm_num, fun ρ e => ?_⟩; simp [neighborLogRadius] <;> ring1)

theorem neg_two_lt_and_lt_two_of_abs_add_mul_lt_one {σ ρ e : ℝ} (hσ : |σ| ≤ 1) (hρ : |ρ| < 1) (h : |e + σ * ρ| < 1) : -2 < e ∧ e < 2 := by
  have h1 : |σ * ρ| < 1 := by
    rw [abs_mul]
    calc |σ| * |ρ| ≤ 1 * |ρ| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact hρ
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h
  constructor <;> linarith

theorem isRotationInvariant_radialDataSet {s : ℝ} {I : Set ℝ} {Q : Set (ℝ × ℝ)} {er : ℂ → ℝ} : IsRotationInvariant (radialDataSet s I Q 1 er) := by
  rintro p ⟨h0, hI, hw, h90, hq⟩
  refine ⟨h0, fun u => ⟨mul_ne_zero (Circle.coe_ne_zero u) h0, ?_, hw, h90, ?_⟩⟩
  · show scaledLogNorm s ((u : ℂ) * p.1) ∈ I
    rw [scaledLogNorm_circle_mul]; exact hI
  · show (scaledLogNorm s ((u : ℂ) * p.1), er p.2) ∈ Q
    rw [scaledLogNorm_circle_mul]; exact hq

end RadialRegionHomology
end MonopoleEquations
