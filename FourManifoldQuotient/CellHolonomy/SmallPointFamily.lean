import FourManifoldQuotient.CellHolonomy.FundamentalPieces
import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

noncomputable def circleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / (‖z‖ : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

theorem coe_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : (circleOfNeZero z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem norm_mul_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : (‖z‖ : ℂ) * (circleOfNeZero z hz : ℂ) = z := by
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [coe_circleOfNeZero]; field_simp

theorem continuous_circleOfNeZero {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => circleOfNeZero (f x) (h x) :=
  Continuous.subtype_mk (hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun x => by simpa using h x)) (fun x => (circleOfNeZero (f x) (h x)).2)

noncomputable def negInvConj (x : ℂ) : ℂ := -1 / (starRingEnd ℂ) x

theorem ne_zero_of_mem_midAnnularRegion {x : ℂ} (hx : x ∈ midAnnularRegion) : x ≠ 0 := by
  intro h; have := hx.1; rw [h, norm_zero] at this; norm_num at this

theorem ne_one_of_mem_midAnnularRegion {x : ℂ} (hx : x ∈ midAnnularRegion) : x ≠ 1 := by
  intro h; have := hx.2.2.1; rw [h, sub_self, norm_zero] at this; norm_num at this

theorem conj_ne_zero_of_mem_midAnnularRegion {x : ℂ} (hx : x ∈ midAnnularRegion) : (starRingEnd ℂ) x ≠ 0 := by
  rw [map_ne_zero]; exact ne_zero_of_mem_midAnnularRegion hx

theorem norm_negInvConj {x : ℂ} (_hx : x ∈ midAnnularRegion) : ‖negInvConj x‖ = 1 / ‖x‖ := by
  rw [negInvConj, norm_div, norm_neg, norm_one, RCLike.norm_conj]

theorem norm_negInvConj_add_one {x : ℂ} (hx : x ∈ midAnnularRegion) : ‖negInvConj x + 1‖ = ‖x - 1‖ / ‖x‖ := by
  have hc := conj_ne_zero_of_mem_midAnnularRegion hx
  have : negInvConj x + 1 = ((starRingEnd ℂ) (x - 1)) / (starRingEnd ℂ) x := by
    rw [negInvConj, map_sub, map_one]; field_simp; ring
  rw [this, norm_div, RCLike.norm_conj, RCLike.norm_conj]

def midRegionProdCircle : Set (ℂ × Circle) := {p | p.1 ∈ midAnnularRegion}

structure SmallPointFamily where
  posPoint : ℂ × Circle → ℂ
  negPoint : ℂ × Circle → ℂ
  continuousOn_posPoint : ContinuousOn posPoint (midAnnularRegion ×ˢ univ)
  continuousOn_negPoint : ContinuousOn negPoint (midAnnularRegion ×ˢ univ)
  posPoint_norm_lt_and_re_pos : ∀ x ∈ midAnnularRegion, ∀ ϑ, ‖posPoint (x, ϑ)‖ < 1 / 4 ∧ 0 < (posPoint (x, ϑ) / ϑ).re
  negPoint_norm_lt_and_re_neg : ∀ x ∈ midAnnularRegion, ∀ ϑ, ‖negPoint (x, ϑ)‖ < 1 / 4 ∧ (negPoint (x, ϑ) * x / ϑ).re < 0

namespace SmallPointFamily
variable (Z : SmallPointFamily)

theorem posPoint_ne_zero (p : ↥midRegionProdCircle) : Z.posPoint p.1 ≠ 0 := by
  intro h; have := (Z.posPoint_norm_lt_and_re_pos p.1.1 p.2 p.1.2).2
  have h' : Z.posPoint (p.1.1, p.1.2) = 0 := h
  rw [h', zero_div, Complex.zero_re] at this; exact lt_irrefl _ this

theorem negPoint_ne_zero (p : ↥midRegionProdCircle) : Z.negPoint p.1 ≠ 0 := by
  intro h; have := (Z.negPoint_norm_lt_and_re_neg p.1.1 p.2 p.1.2).2
  have h' : Z.negPoint (p.1.1, p.1.2) = 0 := h
  rw [h', zero_mul, zero_div, Complex.zero_re] at this; exact lt_irrefl _ this

theorem continuous_posPoint : Continuous fun p : ↥midRegionProdCircle => Z.posPoint p.1 :=
  Z.continuousOn_posPoint.comp_continuous continuous_subtype_val (fun p => ⟨p.2, mem_univ _⟩)

theorem continuous_negPoint : Continuous fun p : ↥midRegionProdCircle => Z.negPoint p.1 :=
  Z.continuousOn_negPoint.comp_continuous continuous_subtype_val (fun p => ⟨p.2, mem_univ _⟩)

theorem posPoint_mem_pantsTube (p : ↥midRegionProdCircle) : ((2 * p.1.1 - 1, circleOfNeZero (Z.posPoint p.1) (Z.posPoint_ne_zero p), ‖Z.posPoint p.1‖) :
    ℂ × Circle × ℝ) ∈ pantsTube horizontalTubeRadius := by
  have hx : p.1.1 ∈ midAnnularRegion := p.2
  have hb := (Z.posPoint_norm_lt_and_re_pos p.1.1 hx p.1.2).1
  have hb' : ‖Z.posPoint p.1‖ < 1 / 4 := hb
  refine ⟨fun h => ne_one_of_mem_midAnnularRegion hx (by linear_combination h / 2), fun h => ne_zero_of_mem_midAnnularRegion hx (by linear_combination h / 2),
    norm_pos_iff.2 (Z.posPoint_ne_zero p), ?_⟩
  have e1 : ‖2 * p.1.1 - 1 - 1‖ = 2 * ‖p.1.1 - 1‖ := by
    rw [show 2 * p.1.1 - 1 - 1 = 2 * (p.1.1 - 1) by ring, norm_mul]; norm_num
  have e2 : ‖2 * p.1.1 - 1 + 1‖ = 2 * ‖p.1.1‖ := by
    rw [show 2 * p.1.1 - 1 + 1 = 2 * p.1.1 by ring, norm_mul]; norm_num
  simp only [horizontalTubeRadius, e1, e2]
  have := hx.1; have := hx.2.2.1
  exact lt_min (by linarith) (lt_min (by linarith) (by linarith))

theorem negPoint_mem_pantsTube (p : ↥midRegionProdCircle) : ((2 * negInvConj p.1.1 + 1, circleOfNeZero (Z.negPoint p.1) (Z.negPoint_ne_zero p), ‖Z.negPoint p.1‖) :
    ℂ × Circle × ℝ) ∈ pantsTube horizontalTubeRadius := by
  have hx : p.1.1 ∈ midAnnularRegion := p.2
  have hb := (Z.negPoint_norm_lt_and_re_neg p.1.1 hx p.1.2).1
  have hb' : ‖Z.negPoint p.1‖ < 1 / 4 := hb
  have hc := conj_ne_zero_of_mem_midAnnularRegion hx
  have hn := norm_negInvConj hx
  have hn1 := norm_negInvConj_add_one hx
  have hxpos : 0 < ‖p.1.1‖ := norm_pos_iff.2 (ne_zero_of_mem_midAnnularRegion hx)
  refine ⟨fun h => ?_, fun h => ?_, norm_pos_iff.2 (Z.negPoint_ne_zero p), ?_⟩
  · have h0 : negInvConj p.1.1 = 0 := by linear_combination h / 2
    rw [h0, norm_zero] at hn; have : 0 < 1 / ‖p.1.1‖ := by positivity
    linarith
  · have h0 : negInvConj p.1.1 + 1 = 0 := by linear_combination h / 2
    rw [h0, norm_zero] at hn1
    have : 0 < ‖p.1.1 - 1‖ / ‖p.1.1‖ := div_pos (by linarith [hx.2.2.1]) hxpos
    linarith
  · have e1 : ‖2 * negInvConj p.1.1 + 1 - 1‖ = 2 * ‖negInvConj p.1.1‖ := by
      rw [show 2 * negInvConj p.1.1 + 1 - 1 = 2 * negInvConj p.1.1 by ring, norm_mul]; norm_num
    have e2 : ‖2 * negInvConj p.1.1 + 1 + 1‖ = 2 * ‖negInvConj p.1.1 + 1‖ := by
      rw [show 2 * negInvConj p.1.1 + 1 + 1 = 2 * (negInvConj p.1.1 + 1) by ring, norm_mul]; norm_num
    simp only [horizontalTubeRadius, e1, e2, hn, hn1]
    have h4 := hx.2.1; have h5 := hx.2.2.1
    have i1 : 1 / 4 ≤ 1 / ‖p.1.1‖ := one_div_le_one_div_of_le hxpos h4
    have i2 : 1 / 8 ≤ ‖p.1.1 - 1‖ / ‖p.1.1‖ := by
      rw [le_div_iff₀ hxpos]; linarith
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))

end SmallPointFamily
end PolarSegmentPaths
end FourManifoldQuotient
