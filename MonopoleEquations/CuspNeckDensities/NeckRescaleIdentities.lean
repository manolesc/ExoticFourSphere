import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

lemma latticePoint_re (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).re = j * l := by simp [rectangularLatticePoint]
lemma latticePoint_im (l : ℝ) (j k : ℤ) : (rectangularLatticePoint l j k).im = k * (2 * π) := by simp [rectangularLatticePoint]
lemma stripNeckRescale_re (l l' : ℝ) (z : ℂ) : (stripNeckRescale G Gi l l' z).re = periodicNeckRescale G Gi l l' z.re := by simp [stripNeckRescale]
lemma stripNeckRescale_im (l l' : ℝ) (z : ℂ) : (stripNeckRescale G Gi l l' z).im = z.im := by simp [stripNeckRescale]

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi)
include hN hG

lemma periodicNeckRescale_same_modulus {A : ℝ} (hA : 0 < A) (x : ℝ) : periodicNeckRescale G Gi A A x = x :=
  (((hN G Gi hG).2.2.2.2 A A hA hA).2.1 x).2.1

lemma periodicNeckRescale_odd {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (x : ℝ) : periodicNeckRescale G Gi A A' (-x) = -periodicNeckRescale G Gi A A' x :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.1

lemma periodicNeckRescale_add_int_mul {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (x : ℝ) (j : ℤ) :
    periodicNeckRescale G Gi A A' (x + j * A) = periodicNeckRescale G Gi A A' x + j * A' :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.1 j

lemma periodicNeckRescale_comp_apply {A A' A'' : ℝ} (hA : 0 < A) (hA' : 0 < A') (hA'' : 0 < A'') (x : ℝ) :
    periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' x) = periodicNeckRescale G Gi A A'' x :=
  ((((hN G Gi hG).2.2.2.2 A A' hA hA').1 A'' hA'').1 x).2

lemma strictMono_lineNeckRescale {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') : StrictMono (lineNeckRescale G Gi A A') :=
  strictMono_of_deriv_pos fun x => (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.1

lemma strictMono_periodicNeckRescale {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') : StrictMono (periodicNeckRescale G Gi A A') :=
  strictMono_of_deriv_pos fun x => (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.1

lemma lineNeckRescale_eq_self_of_le {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {x : ℝ} (hx : x ≤ min A A' / 4) :
    lineNeckRescale G Gi A A' x = x :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.1 hx

lemma lineNeckRescale_half {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') : lineNeckRescale G Gi A A' (A / 2) = A' / 2 := by
  have h := (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 (A / 2)).2.2.2.2.1
  rw [show A - A / 2 = A / 2 by ring] at h
  linarith

lemma periodicNeckRescale_eq_lineNeckRescale {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {x : ℝ} (h1 : -(min A A' / 4) ≤ x)
    (h2 : x ≤ A + min A A' / 4) : periodicNeckRescale G Gi A A' x = lineNeckRescale G Gi A A' x :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.1 x).2.2.2.2.2.2.2.2.2.1 h1 h2

lemma periodicNeckRescale_eq_self_of_abs_le {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {x : ℝ} (hx : |x| ≤ min A A' / 4) :
    periodicNeckRescale G Gi A A' x = x := by
  have hm : 0 < min A A' := lt_min hA hA'
  rw [abs_le] at hx
  rw [periodicNeckRescale_eq_lineNeckRescale hN hG hA hA' hx.1 (by linarith [min_le_left A A']), lineNeckRescale_eq_self_of_le hN hG hA hA' hx.2]

lemma periodicNeckRescale_half {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') :
    periodicNeckRescale G Gi A A' (A / 2) = A' / 2 ∧ periodicNeckRescale G Gi A A' (-(A / 2)) = -(A' / 2) := by
  have hm : 0 < min A A' := lt_min hA hA'
  have h : periodicNeckRescale G Gi A A' (A / 2) = A' / 2 := by
    rw [periodicNeckRescale_eq_lineNeckRescale hN hG hA hA' (by linarith) (by linarith), lineNeckRescale_half hN hG hA hA']
  exact ⟨h, by rw [periodicNeckRescale_odd hN hG hA hA', h]⟩

lemma lt_abs_periodicNeckRescale {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {x : ℝ} (hx : min A A' / 4 < |x|) :
    min A A' / 4 < |periodicNeckRescale G Gi A A' x| := by
  have hm : 0 < min A A' := lt_min hA hA'
  have hp := periodicNeckRescale_eq_self_of_abs_le hN hG hA hA' (x := min A A' / 4) (by rw [abs_of_pos (by linarith)])
  have hn := periodicNeckRescale_eq_self_of_abs_le hN hG hA hA' (x := -(min A A' / 4)) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hmo := strictMono_periodicNeckRescale hN hG hA hA'
  rcases lt_abs.1 hx with h | h
  · have := hmo h; rw [hp] at this
    exact lt_of_lt_of_le this (le_abs_self _)
  · have h' : x < -(min A A' / 4) := by linarith
    have := hmo h'; rw [hn] at this
    rw [abs_of_neg (by linarith)]; linarith

lemma stripNeckRescale_add_latticePoint {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (z : ℂ) (j k : ℤ) :
    stripNeckRescale G Gi l l' (z + rectangularLatticePoint l j k) = stripNeckRescale G Gi l l' z + rectangularLatticePoint l' j k := by
  apply Complex.ext
  · simp only [stripNeckRescale_re, Complex.add_re, latticePoint_re]
    exact periodicNeckRescale_add_int_mul hN hG hl hl' z.re j
  · simp only [stripNeckRescale_im, Complex.add_im, latticePoint_im]

lemma stripNeckRescale_eq_self_of_abs_re_le {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') {z : ℂ} (hz : |z.re| ≤ min l l' / 4) :
    stripNeckRescale G Gi l l' z = z := by
  apply Complex.ext
  · rw [stripNeckRescale_re]; exact periodicNeckRescale_eq_self_of_abs_le hN hG hl hl' hz
  · rw [stripNeckRescale_im]

lemma stripNeckRescale_eq_self_or_lt_norm {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (w : ℂ) :
    stripNeckRescale G Gi l l' w = w ∨ (min l l' / 4 < ‖w‖ ∧ min l l' / 4 < ‖stripNeckRescale G Gi l l' w‖) := by
  by_cases h : |w.re| ≤ min l l' / 4
  · exact Or.inl (stripNeckRescale_eq_self_of_abs_re_le hN hG hl hl' h)
  · rw [not_le] at h
    refine Or.inr ⟨lt_of_lt_of_le h (Complex.abs_re_le_norm w), ?_⟩
    have := lt_abs_periodicNeckRescale hN hG hl hl' h
    rw [← stripNeckRescale_re] at this
    exact lt_of_lt_of_le this (Complex.abs_re_le_norm _)

lemma stripNeckRescale_comp {l l' l'' : ℝ} (hl : 0 < l) (hl' : 0 < l') (hl'' : 0 < l'') (z : ℂ) :
    stripNeckRescale G Gi l' l'' (stripNeckRescale G Gi l l' z) = stripNeckRescale G Gi l l'' z := by
  apply Complex.ext
  · simp only [stripNeckRescale_re]; exact periodicNeckRescale_comp_apply hN hG hl hl' hl'' z.re
  · simp only [stripNeckRescale_im]

lemma stripNeckRescale_self {l : ℝ} (hl : 0 < l) (z : ℂ) : stripNeckRescale G Gi l l z = z := by
  apply Complex.ext
  · simp only [stripNeckRescale_re]; exact periodicNeckRescale_same_modulus hN hG hl z.re
  · simp only [stripNeckRescale_im]

lemma stripNeckRescale_neg_conj {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (z : ℂ) :
    stripNeckRescale G Gi l l' (-conj z) = -conj (stripNeckRescale G Gi l l' z) ∧ stripNeckRescale G Gi l l' (-z) = -stripNeckRescale G Gi l l' z := by
  constructor <;> apply Complex.ext <;>
    simp [stripNeckRescale_re, stripNeckRescale_im, periodicNeckRescale_odd hN hG hl hl']

end

lemma norm_eq_exp_logNorm {ζ : ℂ} (h : ζ ≠ 0) : ‖ζ‖ = Real.exp (logNorm ζ) := by
  rw [logNorm, Real.exp_log (norm_pos_iff.2 h)]

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi)
include hN hG

lemma radialNeckRescale_self {A : ℝ} (hA : 0 < A) (ζ : ℂ) : radialNeckMap G Gi A A ζ = ζ :=
  (((hN G Gi hG).2.2.2.2 A A hA hA).2.2 ζ).1

lemma radialNeckRescale_comp {A A' A'' : ℝ} (hA : 0 < A) (hA' : 0 < A') (hA'' : 0 < A'') (ζ : ℂ) :
    radialNeckMap G Gi A' A'' (radialNeckMap G Gi A A' ζ) = radialNeckMap G Gi A A'' ζ :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').1 A'' hA'').2 ζ

lemma radialNeckRescale_neg_conj {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (ζ : ℂ) :
    radialNeckMap G Gi A A' (-conj ζ) = -conj (radialNeckMap G Gi A A' ζ) ∧ radialNeckMap G Gi A A' (-ζ) = -radialNeckMap G Gi A A' ζ :=
  ⟨(((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.1, (((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.2.1⟩

lemma logNorm_radialNeckRescale {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ} (hζ : ζ ≠ 0) :
    radialNeckMap G Gi A A' ζ ≠ 0 ∧ -logNorm (radialNeckMap G Gi A A' ζ) = lineNeckRescale G Gi (2 * A) (2 * A') (-logNorm ζ) :=
  ⟨((((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.1 hζ).1,
    ((((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.1 hζ).2.1⟩

lemma radialNeckRescale_eq_self_of_exp_le_norm {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ} (h : Real.exp (-(min A A' / 2)) ≤ ‖ζ‖) :
    radialNeckMap G Gi A A' ζ = ζ :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.2.1 h

lemma radialNeckRescale_eq_mul_exp_of_norm_le {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ}
    (h : ‖ζ‖ ≤ Real.exp (-(2 * A) + min A A' / 2)) : radialNeckMap G Gi A A' ζ = ζ * Real.exp (2 * A - 2 * A') :=
  (((hN G Gi hG).2.2.2.2 A A' hA hA').2.2 ζ).2.2.2.2.2 h

lemma norm_radialNeckRescale_le_one {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ} (h : ‖ζ‖ ≤ 1) :
    ‖radialNeckMap G Gi A A' ζ‖ ≤ 1 := by
  by_cases h0 : ζ = 0
  · subst h0; simp [radialNeckMap]
  obtain ⟨hne, hlg⟩ := logNorm_radialNeckRescale hN hG hA hA' h0
  have h1 : 0 ≤ -logNorm ζ := by
    have := Real.log_nonpos (norm_nonneg ζ) h
    simp only [logNorm]; linarith
  have h2 : lineNeckRescale G Gi (2 * A) (2 * A') 0 = 0 := by
    have hm := lt_min (show 0 < 2 * A by linarith) (show 0 < 2 * A' by linarith)
    exact lineNeckRescale_eq_self_of_le hN hG (by linarith) (by linarith) (by linarith)
  have h3 := (strictMono_lineNeckRescale hN hG (show 0 < 2 * A by linarith) (show 0 < 2 * A' by linarith)).monotone h1
  rw [h2, ← hlg] at h3
  rw [norm_eq_exp_logNorm hne]
  exact Real.exp_le_one_iff.2 (by linarith)

lemma norm_radialNeckRescale_lt_two {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ} (h : ‖ζ‖ < 2) :
    ‖radialNeckMap G Gi A A' ζ‖ < 2 := by
  by_cases h1 : ‖ζ‖ ≤ 1
  · linarith [norm_radialNeckRescale_le_one hN hG hA hA' h1]
  · have hm : 0 < min A A' := lt_min hA hA'
    have : Real.exp (-(min A A' / 2)) ≤ ‖ζ‖ := by
      have : Real.exp (-(min A A' / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    rw [radialNeckRescale_eq_self_of_exp_le_norm hN hG hA hA' this]; exact h

lemma norm_radialNeckRescale_lt_exp_neg {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ} (h : ‖ζ‖ < Real.exp (-A)) :
    ‖radialNeckMap G Gi A A' ζ‖ < Real.exp (-A') := by
  by_cases h0 : ζ = 0
  · subst h0; simp [radialNeckMap, Real.exp_pos]
  obtain ⟨hne, hlg⟩ := logNorm_radialNeckRescale hN hG hA hA' h0
  have h1 : A < -logNorm ζ := by
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 h
    simp only [logNorm]; linarith
  have h2 : lineNeckRescale G Gi (2 * A) (2 * A') A = A' := by
    have := lineNeckRescale_half hN hG (show 0 < 2 * A by linarith) (show 0 < 2 * A' by linarith)
    rwa [show 2 * A / 2 = A by ring, show 2 * A' / 2 = A' by ring] at this
  have h3 := strictMono_lineNeckRescale hN hG (show 0 < 2 * A by linarith) (show 0 < 2 * A' by linarith) h1
  rw [h2, ← hlg] at h3
  rw [norm_eq_exp_logNorm hne]
  exact Real.exp_lt_exp.2 (by linarith)

end

lemma eq_latticeReduce_add_latticePoint (l : ℝ) (z : ℂ) : z = latticeReduce l z + rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) := by simp [latticeReduce]

lemma latticeIndex_latticeReduce_eq_zero (hA : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : realLatticeIndex l (latticeReduce l z) = 0 ∧ imagLatticeIndex (latticeReduce l z) = 0 := by
  have h := ((hA.abs_re_le_abs_im_le_reduce l hl (latticeReduce l z)).2.2 (realLatticeIndex l z) (imagLatticeIndex z))
  rw [← eq_latticeReduce_add_latticePoint] at h
  constructor <;> omega

lemma re_latticeReduce_mem_Ico {l : ℝ} (hl : 0 < l) (z : ℂ) : -(l / 2) ≤ (latticeReduce l z).re ∧ (latticeReduce l z).re < l / 2 := by
  have h1 := sub_half_lt_round (z.re / l)
  have h2 := round_le_add_half (z.re / l)
  have hre : (latticeReduce l z).re = z.re - (round (z.re / l) : ℝ) * l := by
    simp [latticeReduce, latticePoint_re, realLatticeIndex]
  have e : z.re = z.re / l * l := by field_simp
  rw [hre]
  constructor <;> nlinarith

lemma latticeReduce_stripNeckRescale (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hA : TwoArtanhHalfProperties) {l l' : ℝ} (hl : 10 < l) (hl' : 10 < l') (z : ℂ) :
    realLatticeIndex l' (stripNeckRescale G Gi l l' z) = realLatticeIndex l z ∧ imagLatticeIndex (stripNeckRescale G Gi l l' z) = imagLatticeIndex z ∧
      latticeReduce l' (stripNeckRescale G Gi l l' z) = stripNeckRescale G Gi l l' (latticeReduce l z) := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have hs : stripNeckRescale G Gi l l' z = stripNeckRescale G Gi l l' (latticeReduce l z) + rectangularLatticePoint l' (realLatticeIndex l z) (imagLatticeIndex z) := by
    conv_lhs => rw [eq_latticeReduce_add_latticePoint l z]
    exact stripNeckRescale_add_latticePoint hN hG l0 l0' _ _ _
  have hj0 : realLatticeIndex l' (stripNeckRescale G Gi l l' (latticeReduce l z)) = 0 := by
    unfold realLatticeIndex; rw [round_eq_zero_iff, stripNeckRescale_re]
    obtain ⟨a1, a2⟩ := re_latticeReduce_mem_Ico l0 z
    obtain ⟨b1, b2⟩ := periodicNeckRescale_half hN hG l0 l0'
    have c1 := (strictMono_periodicNeckRescale hN hG l0 l0').monotone a1
    have c2 := strictMono_periodicNeckRescale hN hG l0 l0' a2
    rw [b2] at c1; rw [b1] at c2
    constructor
    · rw [le_div_iff₀ l0']; linarith
    · rw [div_lt_iff₀ l0']; linarith
  have hk0 : imagLatticeIndex (stripNeckRescale G Gi l l' (latticeReduce l z)) = 0 := by
    have := (latticeIndex_latticeReduce_eq_zero hA (by linarith : (4:ℝ) ≤ l) z).2
    unfold imagLatticeIndex at this ⊢; rwa [stripNeckRescale_im]
  have H := (hA.abs_re_le_abs_im_le_reduce l' (by linarith) (stripNeckRescale G Gi l l' (latticeReduce l z))).2.2 (realLatticeIndex l z) (imagLatticeIndex z)
  rw [← hs, hj0, hk0] at H
  refine ⟨by omega, by omega, ?_⟩
  rw [latticeReduce, H.1, H.2.1, hs]; simp

end MonopoleEquations.RadialNeckRescaleTransplant
