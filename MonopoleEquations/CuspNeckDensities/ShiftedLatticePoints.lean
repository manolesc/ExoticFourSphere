import MonopoleEquations.CuspNeckDensities.PunctureRatioBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

def IsShiftedLatticePoint (l q : ℝ) (z : ℂ) : Prop := Real.cos (2 * π * (z.re - q) / l) = 1 ∧ Real.cos z.im = 1

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]
lemma latticePoint_im (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).im = 2 * π * k := by simp [rectangularLatticePoint]; ring

lemma exists_latticePoint_add_iff_isShiftedLatticePoint (l q : ℝ) (hl : 0 < l) (z : ℂ) : (∃ j k : ℤ, z = rectangularLatticePoint l j k + (q : ℂ)) ↔ IsShiftedLatticePoint l q z := by
  constructor
  · rintro ⟨j, k, rfl⟩
    simp only [IsShiftedLatticePoint, add_re, add_im, ofReal_re, ofReal_im, latticePoint_re, latticePoint_im]
    constructor
    · rw [show 2 * π * (↑j * l + q - q) / l = (j : ℝ) * (2 * π) by field_simp; ring]
      exact Real.cos_int_mul_two_pi j
    · rw [show 2 * π * (k : ℝ) + 0 = (k : ℝ) * (2 * π) by ring]
      exact Real.cos_int_mul_two_pi k
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h2
    rw [eq_div_iff hl.ne'] at hn
    have e1 : 2 * π * (z.re - q) = 2 * π * (n * l) := by linear_combination (-1 : ℝ) * hn
    have e2 := mul_left_cancel₀ Real.two_pi_pos.ne' e1
    refine ⟨n, m, Complex.ext ?_ ?_⟩
    · simp only [add_re, ofReal_re, latticePoint_re]; linear_combination e2
    · simp only [add_im, ofReal_im, latticePoint_im]; linear_combination (-1 : ℝ) * hm

lemma latticeReduce_add_latticePoint (h : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) (j k : ℤ) :
    latticeReduce l (z + rectangularLatticePoint l j k) = latticeReduce l z := ((h.abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.1

lemma latticeReduce_of_norm_lt_two (h : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) {q : ℂ} (hq : ‖q‖ < 2) : latticeReduce l q = q := by
  have := ((h.abs_re_le_abs_im_le_reduce l hl q).2.2 0 0).2.2.2 (by simpa [rectangularLatticePoint] using hq)
  unfold latticeReduce; rw [this.1, this.2]; simp [rectangularLatticePoint]

lemma mem_offPunctures_iff (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (z : ℂ) :
    z ∈ offPunctures l ↔ ∀ j k : ℤ, z ≠ rectangularLatticePoint l j k + ((puncturePos l : ℝ) : ℂ) ∧ z ≠ rectangularLatticePoint l j k - ((puncturePos l : ℝ) : ℂ) := by
  have hl4 : (4 : ℝ) ≤ l := by linarith
  have hp : ‖((puncturePos l : ℝ) : ℂ)‖ < 2 := by rw [norm_puncturePos l hl]; linarith [(puncturePos_pos_and_le l hl).2]
  have hm : ‖-((puncturePos l : ℝ) : ℂ)‖ < 2 := by rw [norm_neg]; exact hp
  unfold offPunctures; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ j k; constructor
    · rintro rfl; apply h1
      rw [show rectangularLatticePoint l j k + ((puncturePos l : ℝ) : ℂ) = ((puncturePos l : ℝ) : ℂ) + rectangularLatticePoint l j k by ring,
        latticeReduce_add_latticePoint h hl4, latticeReduce_of_norm_lt_two h hl4 hp]
    · rintro rfl; apply h2
      rw [show rectangularLatticePoint l j k - ((puncturePos l : ℝ) : ℂ) = -((puncturePos l : ℝ) : ℂ) + rectangularLatticePoint l j k by ring,
        latticeReduce_add_latticePoint h hl4, latticeReduce_of_norm_lt_two h hl4 hm]
  · intro H; constructor
    · intro e; apply (H (realLatticeIndex l z) (imagLatticeIndex z)).1; unfold latticeReduce at e; linear_combination e
    · intro e; apply (H (realLatticeIndex l z) (imagLatticeIndex z)).2; unfold latticeReduce at e; linear_combination e

lemma mem_offPunctures_iff_not_isShiftedLatticePoint (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (z : ℂ) :
    z ∈ offPunctures l ↔ ¬ IsShiftedLatticePoint l (puncturePos l) z ∧ ¬ IsShiftedLatticePoint l (-puncturePos l) z := by
  have l0 : 0 < l := by linarith
  rw [mem_offPunctures_iff h l hl]
  constructor
  · intro H; constructor
    · intro hc; obtain ⟨j, k, e⟩ := (exists_latticePoint_add_iff_isShiftedLatticePoint l _ l0 z).2 hc; exact (H j k).1 e
    · intro hc; obtain ⟨j, k, e⟩ := (exists_latticePoint_add_iff_isShiftedLatticePoint l _ l0 z).2 hc
      exact (H j k).2 (by rw [e]; push_cast; ring)
  · rintro ⟨h1, h2⟩ j k; constructor
    · intro e; exact h1 ((exists_latticePoint_add_iff_isShiftedLatticePoint l _ l0 z).1 ⟨j, k, e⟩)
    · intro e; exact h2 ((exists_latticePoint_add_iff_isShiftedLatticePoint l _ l0 z).1 ⟨j, k, by rw [e]; push_cast; ring⟩)

lemma isClosed_setOf_isShiftedLatticePoint (l q : ℝ) : IsClosed {z : ℂ | IsShiftedLatticePoint l q z} := by
  unfold IsShiftedLatticePoint
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

lemma isShiftedLatticePoint_neg_conj_iff (l q : ℝ) (z : ℂ) : IsShiftedLatticePoint l q (-conj z) ↔ IsShiftedLatticePoint l (-q) z := by
  unfold IsShiftedLatticePoint
  simp only [neg_re, conj_re, neg_im, conj_im, neg_neg]
  rw [show 2 * π * (-z.re - q) / l = -(2 * π * (z.re - -q) / l) by ring, Real.cos_neg]

lemma isOpen_offPunctures_and_invariant (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) :
    IsOpen (offPunctures l) ∧ ∀ z j k, (z + rectangularLatticePoint l j k ∈ offPunctures l ↔ z ∈ offPunctures l) ∧ (-conj z ∈ offPunctures l ↔ z ∈ offPunctures l) ∧
      (z ∈ offPunctures l ↔ ∀ j k : ℤ, z ≠ rectangularLatticePoint l j k + ((puncturePos l : ℝ) : ℂ) ∧ z ≠ rectangularLatticePoint l j k - ((puncturePos l : ℝ) : ℂ)) := by
  have hl4 : (4 : ℝ) ≤ l := by linarith
  refine ⟨?_, fun z j k => ⟨?_, ?_, mem_offPunctures_iff h l hl z⟩⟩
  · have e : offPunctures l = {z | IsShiftedLatticePoint l (puncturePos l) z}ᶜ ∩ {z | IsShiftedLatticePoint l (-puncturePos l) z}ᶜ := by
      ext z; rw [mem_offPunctures_iff_not_isShiftedLatticePoint h l hl]; rfl
    rw [e]; exact (isClosed_setOf_isShiftedLatticePoint _ _).isOpen_compl.inter (isClosed_setOf_isShiftedLatticePoint _ _).isOpen_compl
  · unfold offPunctures; simp only [mem_ofPred_eq]; rw [latticeReduce_add_latticePoint h hl4]
  · rw [mem_offPunctures_iff_not_isShiftedLatticePoint h l hl, mem_offPunctures_iff_not_isShiftedLatticePoint h l hl, isShiftedLatticePoint_neg_conj_iff, isShiftedLatticePoint_neg_conj_iff, neg_neg]; exact and_comm

end MonopoleEquations.PunctureLocalCoordinates
