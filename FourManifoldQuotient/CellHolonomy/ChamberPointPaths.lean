import FourManifoldQuotient.CellHolonomy.HolonomyTurnsFactorization

open Set unitInterval Real

namespace FourManifoldQuotient
open GenericLocusHolonomy
namespace GenericLocusWinding

noncomputable def affineSegment (p q : ℂ × ℂ) (t : I) : ℂ × ℂ := p + (t : ℝ) • (q - p)

theorem arrangementForm_affineSegment (i : Fin 5) (p q : ℂ × ℂ) (t : I) :
    arrangementForm i (affineSegment p q t) = arrangementForm i p + ((t : ℝ) : ℂ) * (arrangementForm i q - arrangementForm i p) := by
  fin_cases i <;> simp [arrangementForm, affineSegment, Complex.real_smul] <;> ring

theorem int_mul_segment_mem_slitPlane {s : ℤ} {A B : ℂ} (hA : A.im = 0) (hsA : 0 < (s : ℝ) * A.re) (hB : B.im ≠ 0)
    (t : I) : (s : ℂ) * (A + ((t : ℝ) : ℂ) * (B - A)) ∈ Complex.slitPlane := by
  apply mem_slitPlane_of_im_eq_zero_imp_re_pos
  intro h
  have eim : ((s : ℂ) * (A + ((t : ℝ) : ℂ) * (B - A))).im = (s : ℝ) * ((t : ℝ) * B.im) := by
    simp [Complex.mul_im, hA]
  have ere : ((s : ℂ) * (A + ((t : ℝ) : ℂ) * (B - A))).re =
      (s : ℝ) * (A.re + t * (B.re - A.re)) := by
    simp [Complex.mul_re, hA]
  rw [eim] at h
  rw [ere]
  have hs : (s : ℝ) ≠ 0 := by rintro h0; rw [h0] at hsA; simp at hsA
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 hs
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2]; simpa using hsA
    · exact absurd h2 hB

def IsRealChamberPoint (C : Fin 12) (r : ℂ × ℂ) : Prop := ∀ i, (arrangementForm i r).im = 0 ∧ 0 < (chamberSignVector C i : ℝ) * (arrangementForm i r).re

def ArrangementFormsImNeZero (p : ℂ × ℂ) : Prop := ∀ i, (arrangementForm i p).im ≠ 0

theorem chamberSignVector_mul_arrangementForm_segment_mem_slitPlane {C : Fin 12} {r p : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) (t : I) (i : Fin 5) :
    (chamberSignVector C i : ℂ) * arrangementForm i (affineSegment r p t) ∈ Complex.slitPlane := by
  rw [arrangementForm_affineSegment]; exact int_mul_segment_mem_slitPlane (hr i).1 (hr i).2 (hp i) t

theorem affineSegment_mem_arrangementComplement {C : Fin 12} {r p : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) (t : I) :
    affineSegment r p t ∈ arrangementComplement := fun i h => by
  have := chamberSignVector_mul_arrangementForm_segment_mem_slitPlane hr hp t i
  rw [h, mul_zero] at this
  exact Complex.slitPlane_ne_zero this rfl

theorem mem_arrangementComplement_of_isRealChamberPoint {C : Fin 12} {r : ℂ × ℂ} (hr : IsRealChamberPoint C r) : r ∈ arrangementComplement := fun i h => by
  have := (hr i).2; rw [h] at this; simp at this

theorem mem_arrangementComplement_of_arrangementFormsImNeZero {p : ℂ × ℂ} (hp : ArrangementFormsImNeZero p) : p ∈ arrangementComplement := fun i h => hp i (by rw [h]; simp)

noncomputable def segmentPathFromChamberPoint {C : Fin 12} {r p : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) :
    Path (⟨r, mem_arrangementComplement_of_isRealChamberPoint hr⟩ : ↥arrangementComplement) ⟨p, mem_arrangementComplement_of_arrangementFormsImNeZero hp⟩ where
  toFun t := ⟨affineSegment r p t, affineSegment_mem_arrangementComplement hr hp t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold affineSegment; fun_prop
  source' := by ext : 1; simp [affineSegment]
  target' := by ext : 1; simp [affineSegment]

theorem segmentPathFromChamberPoint_mem_chamberSlitSet {C : Fin 12} {r p : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) (t : I) :
    segmentPathFromChamberPoint hr hp t ∈ chamberSlitSet C := fun i => chamberSignVector_mul_arrangementForm_segment_mem_slitPlane hr hp t i

noncomputable def pathThroughChamberPoint {C : Fin 12} {r p q : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) (hq : ArrangementFormsImNeZero q) :
    Path (⟨p, mem_arrangementComplement_of_arrangementFormsImNeZero hp⟩ : ↥arrangementComplement) ⟨q, mem_arrangementComplement_of_arrangementFormsImNeZero hq⟩ :=
  (segmentPathFromChamberPoint hr hp).symm.trans (segmentPathFromChamberPoint hr hq)

theorem pathThroughChamberPoint_mem_chamberSlitSet {C : Fin 12} {r p q : ℂ × ℂ} (hr : IsRealChamberPoint C r) (hp : ArrangementFormsImNeZero p) (hq : ArrangementFormsImNeZero q) (t : I) :
    pathThroughChamberPoint hr hp hq t ∈ chamberSlitSet C := by
  have := Path.trans_range (segmentPathFromChamberPoint hr hp).symm (segmentPathFromChamberPoint hr hq) ▸ mem_range_self (f := pathThroughChamberPoint hr hp hq) t
  rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact segmentPathFromChamberPoint_mem_chamberSlitSet hr hp _
  · rw [← hu]; exact segmentPathFromChamberPoint_mem_chamberSlitSet hr hq _

theorem circleExp_arg_neg_add_pi_eq_phase (z : ℂ) (hz : z ≠ 0) : Circle.exp (Complex.arg (-z) + π) = phase z := by
  rw [Circle.exp_add, phase_eq_normalizeToCircle z hz, show Circle.exp (Complex.arg (-z)) = phase (-z) from rfl,
    phase_eq_normalizeToCircle (-z) (neg_ne_zero.2 hz)]
  apply Subtype.ext
  show (-z) / (‖-z‖ : ℂ) * Complex.exp (π * Complex.I) = z / (‖z‖ : ℂ)
  rw [Complex.exp_pi_mul_I, norm_neg]
  ring

theorem floor_arg_add_pi_div_two_pi_eq_zero_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ⌊(Complex.arg z + π) / (2 * π)⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 : Complex.arg z < π := by
    rw [Complex.arg_lt_pi_iff]
    rw [Complex.mem_slitPlane_iff] at hz
    rcases hz with h | h
    · exact Or.inl h.le
    · exact Or.inr h
  constructor
  · apply div_nonneg <;> linarith [pi_pos]
  · rw [div_lt_one (by linarith [pi_pos])]; linarith

theorem continuous_path_fst_fst {p q : ↥arrangementComplement} (γ : Path p q) : Continuous fun t => (γ t).1.1 :=
  continuous_fst.comp (continuous_subtype_val.comp γ.continuous)

theorem pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one {C : Fin 12} (hC : chamberSignVector C 0 = 1) {p q : ↥arrangementComplement} (γ : Path p q)
    (hγ : ∀ t, γ t ∈ chamberSlitSet C) :
    pathTurns ((γ.map coordChangeMap.continuous).map angleMap.continuous) =
      ⌊Complex.arg q.1.1 / (2 * π)⌋ - ⌊Complex.arg p.1.1 / (2 * π)⌋ := by
  have hs : ∀ t, (γ t).1.1 ∈ Complex.slitPlane := fun t => by
    have := hγ t 0; simpa [arrangementForm, hC] using this
  let θ : C(I, ℝ) := ⟨fun t => Complex.arg (γ t).1.1, continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (hs t)).comp (f := fun t => (γ t).1.1) (continuous_path_fst_fst γ).continuousAt⟩
  rw [pathTurns_eq_angleTurns _ θ (fun t => ?_)]
  · unfold angleTurns
    simp [θ]
  · show Circle.exp (Complex.arg (γ t).1.1) = angleMap (coordChangeMap (γ t))
    rw [angleMap_eq_phase]; rfl

theorem pathTurns_eq_zero_of_chamberSignVector_eq_neg_one {C : Fin 12} (hC : chamberSignVector C 0 = -1) {p q : ↥arrangementComplement} (γ : Path p q)
    (hγ : ∀ t, γ t ∈ chamberSlitSet C) : pathTurns ((γ.map coordChangeMap.continuous).map angleMap.continuous) = 0 := by
  have hs : ∀ t, -(γ t).1.1 ∈ Complex.slitPlane := fun t => by
    have := hγ t 0; simpa [arrangementForm, hC] using this
  let θ : C(I, ℝ) := ⟨fun t => Complex.arg (-(γ t).1.1) + π, by
    refine Continuous.add (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
    exact (Complex.continuousAt_arg (hs t)).comp (f := fun t => -(γ t).1.1) (continuous_path_fst_fst γ).neg.continuousAt⟩
  rw [pathTurns_eq_angleTurns _ θ (fun t => ?_)]
  · unfold angleTurns
    show ⌊(Complex.arg (-(γ 1).1.1) + π) / (2 * π)⌋ -
      ⌊(Complex.arg (-(γ 0).1.1) + π) / (2 * π)⌋ = 0
    rw [floor_arg_add_pi_div_two_pi_eq_zero_of_mem_slitPlane (hs 1), floor_arg_add_pi_div_two_pi_eq_zero_of_mem_slitPlane (hs 0)]; rfl
  · show Circle.exp (Complex.arg (-(γ t).1.1) + π) = angleMap (coordChangeMap (γ t))
    rw [angleMap_eq_phase, circleExp_arg_neg_add_pi_eq_phase _ (by simpa [arrangementForm] using (γ t).2 0)]; rfl

end GenericLocusWinding
end FourManifoldQuotient
