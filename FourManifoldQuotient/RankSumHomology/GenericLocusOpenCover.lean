import FourManifoldQuotient.RankSumHomology.GenericLocusRankSumStatement
import FourManifoldQuotient.RankSumHomology.RotationInvariantRankSumBasics

open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric Function

namespace FourManifoldQuotient
namespace RotationInvariantAlternatingRankSum

theorem mem_arrangementComplement {p : ComplexTwoSpace} : p ∈ arrangementComplement ↔ p.1 ≠ 0 ∧ p.2 + 1 + p.1 ≠ 0 ∧ p.2 + 1 - p.1 ≠ 0 ∧
    p.2 - 1 + p.1 ≠ 0 ∧ p.2 - 1 - p.1 ≠ 0 := by
  simp only [arrangementComplement, arrangementForm, mem_setOf_eq, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

theorem ne_zero_of_eq_mul_sub_one {a b c : ℂ} (hc : c ≠ 0) (hb : b ≠ 1) (h : a = c * (b - 1)) : a ≠ 0 := by
  rw [h]; exact mul_ne_zero hc (sub_ne_zero.2 hb)

theorem ne_one_of_eq_mul_sub_one {a b c : ℂ} (ha : a ≠ 0) (h : a = c * (b - 1)) : b ≠ 1 := by
  rintro rfl; apply ha; rw [h]; ring

def genericLocusSndNeZero : Set ComplexTwoSpace := {u | u ∈ genericLocus ∧ u.2 ≠ 0}
def sndZeroNbhd : Set ComplexTwoSpace := {u | u.1 ≠ 0 ∧ ‖u.2‖ * (1 + ‖u.1‖) < 1 / 2}
def puncturedSndZeroNbhd : Set ComplexTwoSpace := {u | u ∈ sndZeroNbhd ∧ u.2 ≠ 0}

theorem mk_one_add_sub_two_div_mem_arrangementComplement {u : ComplexTwoSpace} (hu : u ∈ genericLocusSndNeZero) : (u.1, 1 + u.1 - 2 / u.2) ∈ arrangementComplement := by
  obtain ⟨⟨hx, h1, h2, h3⟩, hs⟩ := hu
  have hc : (2 : ℂ) / u.2 ≠ 0 := div_ne_zero two_ne_zero hs
  refine mem_arrangementComplement.2 ⟨hx, ne_zero_of_eq_mul_sub_one hc h3 (by field_simp; ring), ne_zero_of_eq_mul_sub_one hc h1 (by field_simp; ring),
    ne_zero_of_eq_mul_sub_one hc h2 (by field_simp; ring), ?_⟩
  simp only
  rw [show 1 + u.1 - 2 / u.2 - 1 - u.1 = -(2 / u.2) by ring]
  exact neg_ne_zero.2 hc

theorem mk_two_div_mem_genericLocusSndNeZero {p : ComplexTwoSpace} (hp : p ∈ arrangementComplement) : (p.1, 2 / (1 + p.1 - p.2)) ∈ genericLocusSndNeZero := by
  obtain ⟨hx, h1, h2, h3, h4⟩ := mem_arrangementComplement.1 hp
  have hd : 1 + p.1 - p.2 ≠ 0 := by
    intro h; apply h4; linear_combination -h
  refine ⟨⟨hx, ne_one_of_eq_mul_sub_one (c := 1 + p.1 - p.2) h2 (by field_simp; ring), ne_one_of_eq_mul_sub_one (b := p.1 * (2 / (1 + p.1 - p.2)))
    (c := 1 + p.1 - p.2) h3 (by field_simp; ring), ne_one_of_eq_mul_sub_one (b := (1 + p.1) * (2 / (1 + p.1 - p.2)))
    (c := 1 + p.1 - p.2) h1 (by field_simp; ring)⟩, div_ne_zero two_ne_zero hd⟩

noncomputable def homeomorphArrangementComplement : ↥genericLocusSndNeZero ≃ₜ ↥arrangementComplement where
  toFun u := ⟨(u.1.1, 1 + u.1.1 - 2 / u.1.2), mk_one_add_sub_two_div_mem_arrangementComplement u.2⟩
  invFun p := ⟨(p.1.1, 2 / (1 + p.1.1 - p.1.2)), mk_two_div_mem_genericLocusSndNeZero p.2⟩
  left_inv u := by
    obtain ⟨u, hu⟩ := u
    have hs : u.2 ≠ 0 := hu.2
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only
    rw [show 1 + u.1 - (1 + u.1 - 2 / u.2) = 2 / u.2 by ring]
    field_simp
  right_inv p := by
    obtain ⟨p, hp⟩ := p
    have hd : 1 + p.1 - p.2 ≠ 0 := by
      intro h; apply (mem_arrangementComplement.1 hp).2.2.2.2; linear_combination -h
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact (by fun_prop : Continuous fun u : ↥genericLocusSndNeZero => 1 + u.1.1).sub
      (Continuous.div continuous_const (by fun_prop) fun u => u.2.2)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    refine Continuous.div continuous_const (by fun_prop) fun p => ?_
    intro h; apply (mem_arrangementComplement.1 p.2).2.2.2.2; linear_combination -h

theorem isOpen_genericLocus : IsOpen genericLocus := by
  have e : genericLocus = {u : ComplexTwoSpace | u.1 ≠ 0} ∩ ({u : ComplexTwoSpace | u.2 ≠ 1} ∩ ({u : ComplexTwoSpace | u.1 * u.2 ≠ 1} ∩
      {u : ComplexTwoSpace | (1 + u.1) * u.2 ≠ 1})) := by
    ext u; simp [genericLocus]
  rw [e]
  exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter ((isOpen_ne_fun (by fun_prop)
    (by fun_prop)).inter ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    (isOpen_ne_fun (by fun_prop) (by fun_prop))))

theorem isOpen_genericLocusSndNeZero : IsOpen genericLocusSndNeZero :=
  isOpen_genericLocus.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))

theorem isOpen_sndZeroNbhd : IsOpen sndZeroNbhd :=
  (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun u : ComplexTwoSpace => ‖u.2‖ * (1 + ‖u.1‖)) (by fun_prop) continuous_const)

theorem mem_genericLocus_of_mem_sndZeroNbhd {u : ComplexTwoSpace} (hu : u ∈ sndZeroNbhd) : u ∈ genericLocus := by
  obtain ⟨hx, hb⟩ := hu
  have n1 := norm_nonneg u.1
  have n2 := norm_nonneg u.2
  have hs : ‖u.2‖ < 1 / 2 := by nlinarith
  refine ⟨hx, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, norm_one] at hs; norm_num at hs
  · have := congrArg norm h
    rw [norm_mul, norm_one] at this
    nlinarith
  · have := congrArg norm h
    rw [norm_mul, norm_one] at this
    have := norm_add_le (1 : ℂ) u.1
    rw [norm_one] at this
    nlinarith

theorem genericLocusSndNeZero_union_sndZeroNbhd : genericLocusSndNeZero ∪ sndZeroNbhd = genericLocus := by
  ext u; constructor
  · rintro (h | h)
    · exact h.1
    · exact mem_genericLocus_of_mem_sndZeroNbhd h
  · intro h
    by_cases hs : u.2 = 0
    · right; refine ⟨h.1, ?_⟩; rw [hs, norm_zero, zero_mul]; norm_num
    · left; exact ⟨h, hs⟩

theorem genericLocusSndNeZero_inter_sndZeroNbhd : genericLocusSndNeZero ∩ sndZeroNbhd = puncturedSndZeroNbhd := by
  ext u; constructor
  · rintro ⟨⟨_, hs⟩, hu⟩; exact ⟨hu, hs⟩
  · rintro ⟨hu, hs⟩; exact ⟨⟨mem_genericLocus_of_mem_sndZeroNbhd hu, hs⟩, hu⟩

end RotationInvariantAlternatingRankSum
end FourManifoldQuotient
