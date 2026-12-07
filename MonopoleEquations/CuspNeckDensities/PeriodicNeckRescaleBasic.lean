import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicNeckRescale
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {G Gi : ℝ → ℝ}

theorem neckRescale_spec [h : Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hx : x ∈ Ioo 0 A) :
    neckRescale G Gi A A' x ∈ Ioo 0 A' ∧ neckRescale G Gi A A x = x ∧
      neckRescale G Gi A A' (A - x) = A' - neckRescale G Gi A A' x ∧
      (∀ A'', 0 < A'' → neckRescale G Gi A' A'' (neckRescale G Gi A A' x) = neckRescale G Gi A A'' x) ∧
      (x ≤ A / 4 → x ≤ A' / 4 → neckRescale G Gi A A' x = x) ∧ 0 < deriv (neckRescale G Gi A A') x :=
  (h.out G Gi hG).1 A A' x hA hA' hx

theorem lineNeckRescale_of_nonpos {A A' x : ℝ} (hx : x ≤ 0) : lineNeckRescale G Gi A A' x = x := by
  unfold lineNeckRescale; rw [if_pos hx]

theorem lineNeckRescale_of_ge {A A' x : ℝ} (hA : 0 < A) (hx : A ≤ x) : lineNeckRescale G Gi A A' x = x - A + A' := by
  unfold lineNeckRescale; rw [if_neg (by linarith), if_pos hx]

theorem lineNeckRescale_eq_neckRescale_of_mem_Ioo {A A' x : ℝ} (h0 : 0 < x) (h1 : x < A) : lineNeckRescale G Gi A A' x = neckRescale G Gi A A' x := by
  unfold lineNeckRescale; rw [if_neg (by linarith), if_neg (by linarith)]

theorem lineNeckRescale_self [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A x : ℝ} (hA : 0 < A) : lineNeckRescale G Gi A A x = x := by
  rcases le_or_gt x 0 with h | h
  · exact lineNeckRescale_of_nonpos h
  rcases le_or_gt A x with h' | h'
  · rw [lineNeckRescale_of_ge hA h']; ring
  · rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo h h']; exact (neckRescale_spec hG hA hA ⟨h, h'⟩).2.1

theorem lineNeckRescale_sub_left [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') :
    lineNeckRescale G Gi A A' (A - x) = A' - lineNeckRescale G Gi A A' x := by
  rcases le_or_gt x 0 with h | h
  · rw [lineNeckRescale_of_ge hA (by linarith), lineNeckRescale_of_nonpos h]; ring
  rcases le_or_gt A x with h' | h'
  · rw [lineNeckRescale_of_nonpos (by linarith), lineNeckRescale_of_ge hA h']; ring
  · rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo (by linarith) (by linarith), lineNeckRescale_eq_neckRescale_of_mem_Ioo h h']; exact (neckRescale_spec hG hA hA' ⟨h, h'⟩).2.2.1

theorem lineNeckRescale_of_le_min_div_four [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hx : x ≤ min A A' / 4) : lineNeckRescale G Gi A A' x = x := by
  have h1 := min_le_left A A'; have h2 := min_le_right A A'
  rcases le_or_gt x 0 with h | h
  · exact lineNeckRescale_of_nonpos h
  · rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo h (by linarith)]
    exact (neckRescale_spec hG hA hA' ⟨h, by linarith⟩).2.2.2.2.1 (by linarith) (by linarith)

theorem lineNeckRescale_of_sub_min_div_four_le [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hx : A - min A A' / 4 ≤ x) : lineNeckRescale G Gi A A' x = x - A + A' := by
  have := lineNeckRescale_sub_left hG hA hA' (x := A - x)
  rw [sub_sub_cancel] at this
  rw [this, lineNeckRescale_of_le_min_div_four hG hA hA' (by linarith)]; ring

theorem lineNeckRescale_mem_Ico [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hx : 0 ≤ x) (hx' : x < A) : 0 ≤ lineNeckRescale G Gi A A' x ∧ lineNeckRescale G Gi A A' x < A' := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; rw [lineNeckRescale_of_nonpos le_rfl]; exact ⟨le_rfl, hA'⟩
  · rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo h hx']; have := (neckRescale_spec hG hA hA' ⟨h, hx'⟩).1; exact ⟨this.1.le, this.2⟩

theorem lineNeckRescale_comp [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' A'' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hA'' : 0 < A'') : lineNeckRescale G Gi A' A'' (lineNeckRescale G Gi A A' x) = lineNeckRescale G Gi A A'' x := by
  rcases le_or_gt x 0 with h | h
  · rw [lineNeckRescale_of_nonpos (A := A) (A' := A') h, lineNeckRescale_of_nonpos (A := A') (A' := A'') h, lineNeckRescale_of_nonpos (A := A) (A' := A'') h]
  rcases le_or_gt A x with h' | h'
  · rw [lineNeckRescale_of_ge (A' := A') hA h', lineNeckRescale_of_ge (A' := A'') hA h', lineNeckRescale_of_ge (A' := A'') hA' (x := x - A + A') (by linarith)]
    ring
  · have hm := neckRescale_spec hG hA hA' ⟨h, h'⟩
    rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo h h', lineNeckRescale_eq_neckRescale_of_mem_Ioo hm.1.1 hm.1.2, lineNeckRescale_eq_neckRescale_of_mem_Ioo h h']; exact hm.2.2.2.1 A'' hA''

theorem periodicNeckRescale_intCast_mul_add {A A' r : ℝ} (n : ℤ) (hA : 0 < A) (hr0 : 0 ≤ r) (hr1 : r < A) :
    periodicNeckRescale G Gi A A' (n * A + r) = n * A' + lineNeckRescale G Gi A A' r := by
  have hf : ⌊(n * A + r) / A⌋ = n := by
    rw [Int.floor_eq_iff]; constructor
    · rw [le_div_iff₀ hA]; linarith
    · rw [div_lt_iff₀ hA]; linarith
  unfold periodicNeckRescale; rw [hf, show (n : ℝ) * A + r - n * A = r by ring]

theorem sub_floor_div_mul_nonneg_and_lt {A x : ℝ} (hA : 0 < A) : 0 ≤ x - ⌊x / A⌋ * A ∧ x - ⌊x / A⌋ * A < A := by
  have h1 := Int.floor_le (x / A); have h2 := Int.lt_floor_add_one (x / A)
  rw [le_div_iff₀ hA] at h1; rw [div_lt_iff₀ hA] at h2
  constructor <;> linarith

theorem floor_div_mul_add_sub_eq {A x : ℝ} : (⌊x / A⌋ : ℝ) * A + (x - ⌊x / A⌋ * A) = x := by ring

theorem periodicNeckRescale_add_intCast_mul {A A' x : ℝ} (hA : 0 < A) (j : ℤ) :
    periodicNeckRescale G Gi A A' (x + j * A) = periodicNeckRescale G Gi A A' x + j * A' := by
  have key : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → r < A →
      periodicNeckRescale G Gi A A' (n * A + r + j * A) = periodicNeckRescale G Gi A A' (n * A + r) + j * A' := by
    intro n r h0 h1
    rw [show (n : ℝ) * A + r + j * A = ((n + j : ℤ) : ℝ) * A + r by push_cast; ring,
      periodicNeckRescale_intCast_mul_add _ hA h0 h1, periodicNeckRescale_intCast_mul_add _ hA h0 h1]; push_cast; ring
  have := key ⌊x / A⌋ (x - ⌊x / A⌋ * A) (sub_floor_div_mul_nonneg_and_lt (x := x) hA).1 (sub_floor_div_mul_nonneg_and_lt (x := x) hA).2
  rwa [floor_div_mul_add_sub_eq] at this

theorem periodicNeckRescale_neg [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') :
    periodicNeckRescale G Gi A A' (-x) = -periodicNeckRescale G Gi A A' x := by
  have key : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → r < A →
      periodicNeckRescale G Gi A A' (-(n * A + r)) = -periodicNeckRescale G Gi A A' (n * A + r) := by
    intro n r h0 h1
    rw [periodicNeckRescale_intCast_mul_add _ hA h0 h1]
    rcases eq_or_lt_of_le h0 with h | h
    · subst h
      rw [show -((n : ℝ) * A + 0) = ((-n : ℤ) : ℝ) * A + 0 by push_cast; ring, periodicNeckRescale_intCast_mul_add _ hA le_rfl hA,
        lineNeckRescale_of_nonpos le_rfl]; push_cast; ring
    · rw [show -((n : ℝ) * A + r) = ((-n - 1 : ℤ) : ℝ) * A + (A - r) by push_cast; ring,
        periodicNeckRescale_intCast_mul_add _ hA (by linarith) (by linarith), lineNeckRescale_sub_left hG hA hA']; push_cast; ring
  have := key ⌊x / A⌋ (x - ⌊x / A⌋ * A) (sub_floor_div_mul_nonneg_and_lt (x := x) hA).1 (sub_floor_div_mul_nonneg_and_lt (x := x) hA).2
  rwa [floor_div_mul_add_sub_eq] at this

theorem periodicNeckRescale_comp [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' A'' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hA'' : 0 < A'') : periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' x) = periodicNeckRescale G Gi A A'' x := by
  have key : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → r < A →
      periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' (n * A + r)) = periodicNeckRescale G Gi A A'' (n * A + r) := by
    intro n r h0 h1
    obtain ⟨k0, k1⟩ := lineNeckRescale_mem_Ico hG hA hA' h0 h1
    rw [periodicNeckRescale_intCast_mul_add (A' := A') n hA h0 h1, periodicNeckRescale_intCast_mul_add (A' := A'') n hA h0 h1, periodicNeckRescale_intCast_mul_add n hA' k0 k1, lineNeckRescale_comp hG hA hA' hA'']
  have := key ⌊x / A⌋ (x - ⌊x / A⌋ * A) (sub_floor_div_mul_nonneg_and_lt (x := x) hA).1 (sub_floor_div_mul_nonneg_and_lt (x := x) hA).2
  rwa [floor_div_mul_add_sub_eq] at this

theorem periodicNeckRescale_self [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A x : ℝ} (hA : 0 < A) : periodicNeckRescale G Gi A A x = x := by
  have key : ∀ (n : ℤ) (r : ℝ), 0 ≤ r → r < A → periodicNeckRescale G Gi A A (n * A + r) = n * A + r := by
    intro n r h0 h1
    rw [periodicNeckRescale_intCast_mul_add n hA h0 h1, lineNeckRescale_self hG hA]
  have := key ⌊x / A⌋ (x - ⌊x / A⌋ * A) (sub_floor_div_mul_nonneg_and_lt (x := x) hA).1 (sub_floor_div_mul_nonneg_and_lt (x := x) hA).2
  rwa [floor_div_mul_add_sub_eq] at this

theorem periodicNeckRescale_eq_lineNeckRescale [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (h0 : -(min A A' / 4) ≤ x) (h1 : x ≤ A + min A A' / 4) : periodicNeckRescale G Gi A A' x = lineNeckRescale G Gi A A' x := by
  have m1 := min_le_left A A'; have m2 := min_le_right A A'
  have mp : 0 < min A A' := lt_min hA hA'
  rcases lt_or_ge x 0 with h | h
  · have e := periodicNeckRescale_intCast_mul_add (G := G) (Gi := Gi) (A' := A') (-1) hA (r := x + A) (by linarith) (by linarith)
    rw [show ((-1 : ℤ) : ℝ) * A + (x + A) = x by push_cast; ring] at e
    rw [e, lineNeckRescale_of_sub_min_div_four_le hG hA hA' (x := x + A) (by linarith), lineNeckRescale_of_nonpos h.le]; push_cast; ring
  rcases lt_or_ge x A with h' | h'
  · have e := periodicNeckRescale_intCast_mul_add (G := G) (Gi := Gi) (A' := A') 0 hA (r := x) h h'
    rw [show ((0 : ℤ) : ℝ) * A + x = x by push_cast; ring] at e
    rw [e]; push_cast; ring
  · have e := periodicNeckRescale_intCast_mul_add (G := G) (Gi := Gi) (A' := A') 1 hA (r := x - A) (by linarith) (by linarith)
    rw [show ((1 : ℤ) : ℝ) * A + (x - A) = x by push_cast; ring] at e
    rw [e, lineNeckRescale_of_le_min_div_four hG hA hA' (x := x - A) (by linarith), lineNeckRescale_of_ge hA h']; push_cast; ring

theorem inverse_le_inverse_of_le (hG : IsNeckCoordinate G Gi) {t t' : ℝ} (h : t ≤ t') : Gi t ≤ Gi t' := by
  by_contra hc; rw [not_le] at hc
  have := hG.strictMonoOn (hG.inverse_mem_Ioo t') (hG.inverse_mem_Ioo t) hc
  rw [hG.apply_inverse_apply, hG.apply_inverse_apply] at this; linarith

theorem apply_half_eq_zero (hG : IsNeckCoordinate G Gi) : G (1 / 2) = 0 := by
  have := hG.apply_one_sub (1 / 2); norm_num at this; linarith

theorem inverse_zero_eq_half (hG : IsNeckCoordinate G Gi) : Gi 0 = 1 / 2 := by
  have := hG.inverse_neg 0; rw [neg_zero] at this; linarith

theorem abs_lineNeckRescale_sub_self_le [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hle : A' ≤ A) (h0 : 0 ≤ x) (h1 : x ≤ A) :
    |lineNeckRescale G Gi A A' x / A' - 1 / 2| ≤ |x / A - 1 / 2| := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; rw [lineNeckRescale_of_nonpos le_rfl]; norm_num
  rcases eq_or_lt_of_le h1 with h' | h'
  · rw [h', lineNeckRescale_of_ge hA le_rfl, sub_self, zero_add, div_self hA'.ne', div_self hA.ne']
  rw [lineNeckRescale_eq_neckRescale_of_mem_Ioo h h', neckRescale, mul_div_cancel_left₀ _ hA'.ne']
  have hy0 : 0 < x / A := div_pos h hA
  have hy1 : x / A < 1 := (div_lt_one hA).2 h'
  have hl0 : 0 < A' / A := div_pos hA' hA
  have hl1 : A' / A ≤ 1 := (div_le_one hA).2 hle
  have hGy := hG.inverse_apply_apply (x / A) ⟨hy0, hy1⟩
  rcases le_or_gt (1 / 2) (x / A) with hy | hy
  · have g0 : 0 ≤ G (x / A) := by
      rw [← apply_half_eq_zero hG]; exact hG.strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hy0, hy1⟩ hy
    have a1 : Gi 0 ≤ Gi (A' / A * G (x / A)) := inverse_le_inverse_of_le hG (mul_nonneg hl0.le g0)
    have a2 : Gi (A' / A * G (x / A)) ≤ Gi (G (x / A)) := inverse_le_inverse_of_le hG (by nlinarith)
    rw [inverse_zero_eq_half hG] at a1; rw [hGy] at a2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have g0 : G (x / A) ≤ 0 := by
      rw [← apply_half_eq_zero hG]; exact hG.strictMonoOn.monotoneOn ⟨hy0, hy1⟩ ⟨by norm_num, by norm_num⟩ hy.le
    have a1 : Gi (A' / A * G (x / A)) ≤ Gi 0 := inverse_le_inverse_of_le hG (mul_nonpos_of_nonneg_of_nonpos hl0.le g0)
    have a2 : Gi (G (x / A)) ≤ Gi (A' / A * G (x / A)) := inverse_le_inverse_of_le hG (by nlinarith)
    rw [inverse_zero_eq_half hG] at a1; rw [hGy] at a2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

end MonopoleEquations.PeriodicNeckRescale
