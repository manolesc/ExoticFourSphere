import MonopoleEquations.CuspNeckDensities.NeckRescaleDiffeomorphFamily
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescale
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

theorem isSmoothDiffeomorphFamily_lineNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => lineNeckRescale G Gi p.1 p.2) (fun p => lineNeckRescale G Gi p.2 p.1) := NeckRescale.isSmoothDiffeomorphFamily_lineNeckRescale G Gi h
theorem isSmoothDiffeomorphFamily_periodicNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => periodicNeckRescale G Gi p.1 p.2) (fun p => periodicNeckRescale G Gi p.2 p.1) := NeckRescale.isSmoothDiffeomorphFamily_periodicNeckRescale G Gi h
theorem neckRescale_trans [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') (A'' : ℝ) (hA'' : 0 < A'') (x : ℝ) :
    lineNeckRescale G Gi A' A'' (lineNeckRescale G Gi A A' x) = lineNeckRescale G Gi A A'' x ∧
      periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' x) = periodicNeckRescale G Gi A A'' x := NeckRescale.neckRescale_trans G Gi h A A' hA hA' A'' hA'' x
theorem neckRescale_spec [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') (x : ℝ) :
    lineNeckRescale G Gi A A x = x ∧ periodicNeckRescale G Gi A A x = x ∧ 0 < deriv (lineNeckRescale G Gi A A') x ∧
      0 < deriv (periodicNeckRescale G Gi A A') x ∧ lineNeckRescale G Gi A A' (A - x) = A' - lineNeckRescale G Gi A A' x ∧
      periodicNeckRescale G Gi A A' (-x) = -periodicNeckRescale G Gi A A' x ∧ (∀ j : ℤ, periodicNeckRescale G Gi A A' (x + j * A) = periodicNeckRescale G Gi A A' x + j * A') ∧
      (x ≤ min A A' / 4 → lineNeckRescale G Gi A A' x = x) ∧ (A - min A A' / 4 ≤ x → lineNeckRescale G Gi A A' x = x - A + A') ∧
      (-(min A A' / 4) ≤ x → x ≤ A + min A A' / 4 → periodicNeckRescale G Gi A A' x = lineNeckRescale G Gi A A' x) ∧
      (A' ≤ A → 0 ≤ x → x ≤ A → |lineNeckRescale G Gi A A' x / A' - 1 / 2| ≤ |x / A - 1 / 2|) :=
  NeckRescale.neckRescale_spec G Gi h A A' hA hA' x

theorem neckRescale_self [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) (A : ℝ) (hA : 0 < A) (x : ℝ) : lineNeckRescale G Gi A A x = x ∧ periodicNeckRescale G Gi A A x = x :=
  ⟨(neckRescale_spec h A A hA hA x).1, (neckRescale_spec h A A hA hA x).2.1⟩

theorem min_two_mul_two_mul (A A' : ℝ) : min (2 * A) (2 * A') = 2 * min A A' := by
  rcases le_total A A' with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]

theorem logNorm_mul_exp {ζ : ℂ} (hζ : ζ ≠ 0) (a : ℝ) : logNorm (ζ * (Real.exp a : ℂ)) = logNorm ζ + a := by
  have h1 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  simp only [logNorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a)]
  rw [Real.log_mul h1 (Real.exp_pos a).ne', Real.log_exp]

theorem radialNeckRescale_ne_zero {l l' : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) : radialNeckMap G Gi l l' ζ ≠ 0 :=
  mul_ne_zero hζ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem neg_logNorm_radialNeckRescale {l l' : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    -logNorm (radialNeckMap G Gi l l' ζ) = lineNeckRescale G Gi (2 * l) (2 * l') (-logNorm ζ) := by
  simp only [radialNeckMap]; rw [logNorm_mul_exp hζ]; ring

theorem unitVector_mul_exp (ζ : ℂ) (a : ℝ) : unitVector (ζ * (Real.exp a : ℂ)) = unitVector ζ := by
  simp only [unitVector, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a)]
  have : (Real.exp a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [Complex.ofReal_mul, mul_div_mul_right _ _ this]

theorem radialNeckRescale_radialNeckRescale_eq_mul_exp (l l' l'' : ℝ) (ζ : ℂ) : radialNeckMap G Gi l' l'' (radialNeckMap G Gi l l' ζ) =
    ζ * Real.exp (-logNorm ζ - lineNeckRescale G Gi (2 * l') (2 * l'') (lineNeckRescale G Gi (2 * l) (2 * l') (-logNorm ζ))) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [radialNeckMap]
  have e := neg_logNorm_radialNeckRescale (G := G) (Gi := Gi) (l := l) (l' := l') hζ
  conv_lhs => rw [radialNeckMap]
  rw [← e]
  simp only [radialNeckMap]
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, logNorm_mul_exp hζ]
  congr 3; ring

theorem radialNeckRescale_neg_conj (l l' : ℝ) (ζ : ℂ) : radialNeckMap G Gi l l' (-conj ζ) = -conj (radialNeckMap G Gi l l' ζ) := by
  have : logNorm (-conj ζ) = logNorm ζ := by simp [logNorm]
  simp only [radialNeckMap, this, map_mul, Complex.conj_ofReal]; ring

theorem radialNeckRescale_neg (l l' : ℝ) (ζ : ℂ) : radialNeckMap G Gi l l' (-ζ) = -radialNeckMap G Gi l l' ζ := by
  have : logNorm (-ζ) = logNorm ζ := by simp [logNorm]
  simp only [radialNeckMap, this]; ring

theorem radialNeckRescale_eq_self_of_exp_le_norm [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ}
    (hz : Real.exp (-(min A A' / 2)) ≤ ‖ζ‖) : radialNeckMap G Gi A A' ζ = ζ := by
  have hn : 0 < ‖ζ‖ := lt_of_lt_of_le (Real.exp_pos _) hz
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hn
  have hl : -logNorm ζ ≤ min (2 * A) (2 * A') / 4 := by
    have := Real.log_le_log (Real.exp_pos _) hz
    rw [Real.log_exp] at this
    rw [min_two_mul_two_mul]; simp only [logNorm]; linarith
  have e := (neckRescale_spec h (2 * A) (2 * A') (by linarith) (by linarith) (-logNorm ζ)).2.2.2.2.2.2.2.1 hl
  simp only [radialNeckMap, e, sub_self, Real.exp_zero, Complex.ofReal_one, mul_one]

theorem radialNeckRescale_eq_mul_exp_of_norm_le [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {ζ : ℂ}
    (hz : ‖ζ‖ ≤ Real.exp (-(2 * A) + min A A' / 2)) : radialNeckMap G Gi A A' ζ = ζ * Real.exp (2 * A - 2 * A') := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [radialNeckMap]
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hl : 2 * A - min (2 * A) (2 * A') / 4 ≤ -logNorm ζ := by
    have := Real.log_le_log hn hz
    rw [Real.log_exp] at this
    rw [min_two_mul_two_mul]; simp only [logNorm]; linarith
  have e := (neckRescale_spec h (2 * A) (2 * A') (by linarith) (by linarith) (-logNorm ζ)).2.2.2.2.2.2.2.2.1 hl
  simp only [radialNeckMap, e]
  congr 3; ring

theorem radialNeckRescale_self [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A : ℝ} (hA : 0 < A) (ζ : ℂ) : radialNeckMap G Gi A A ζ = ζ := by
  simp only [radialNeckMap, (neckRescale_self h (2 * A) (by linarith) (-logNorm ζ)).1, sub_self, Real.exp_zero,
    Complex.ofReal_one, mul_one]

theorem radialNeckRescale_trans [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' A'' : ℝ} (hA : 0 < A) (hA' : 0 < A') (hA'' : 0 < A'') (ζ : ℂ) :
    radialNeckMap G Gi A' A'' (radialNeckMap G Gi A A' ζ) = radialNeckMap G Gi A A'' ζ := by
  rw [radialNeckRescale_radialNeckRescale_eq_mul_exp, (neckRescale_trans h (2 * A) (2 * A') (by linarith) (by linarith) (2 * A'') (by linarith) _).1]
  rfl

theorem stripNeckRescale_re (l l' : ℝ) (z : ℂ) : (stripNeckRescale G Gi l l' z).re = periodicNeckRescale G Gi l l' z.re := by simp [stripNeckRescale]
theorem stripNeckRescale_im (l l' : ℝ) (z : ℂ) : (stripNeckRescale G Gi l l' z).im = z.im := by simp [stripNeckRescale]

theorem stripNeckRescale_trans [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' A'' : ℝ} (hA : 0 < A) (hA' : 0 < A') (hA'' : 0 < A'') (z : ℂ) :
    stripNeckRescale G Gi A' A'' (stripNeckRescale G Gi A A' z) = stripNeckRescale G Gi A A'' z := by
  apply Complex.ext
  · rw [stripNeckRescale_re, stripNeckRescale_re, stripNeckRescale_re, (neckRescale_trans h A A' hA hA' A'' hA'' _).2]
  · rw [stripNeckRescale_im, stripNeckRescale_im, stripNeckRescale_im]

theorem stripNeckRescale_self [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A : ℝ} (hA : 0 < A) (z : ℂ) : stripNeckRescale G Gi A A z = z := by
  apply Complex.ext
  · rw [stripNeckRescale_re, (neckRescale_self h A hA _).2]
  · rw [stripNeckRescale_im]

theorem isOpen_positiveQuadrant : IsOpen positiveQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem contDiffAt_radialNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (ζ : ℂ) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => radialNeckMap G Gi q.1.1 q.1.2 q.2) ((A, A'), ζ) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have hev : ∀ᶠ r in 𝓝 (((A, A'), (0 : ℂ)) : (ℝ × ℝ) × ℂ), r.1 ∈ positiveQuadrant ∧
        ‖r.2‖ < Real.exp (-(2 * r.1.1) + min r.1.1 r.1.2 / 2) := by
      refine Filter.Eventually.and
        (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_positiveQuadrant.mem_nhds ⟨hA, hA'⟩)) ?_
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simp only [norm_zero]; exact Real.exp_pos _
    have heq : (fun q : (ℝ × ℝ) × ℂ => radialNeckMap G Gi q.1.1 q.1.2 q.2) =ᶠ[𝓝 ((A, A'), (0 : ℂ))]
        fun r => r.2 * ((Real.exp (2 * r.1.1 - 2 * r.1.2) : ℝ) : ℂ) :=
      hev.mono fun r hr => radialNeckRescale_eq_mul_exp_of_norm_le h (show 0 < r.1.1 ∧ 0 < r.1.2 from hr.1).1
        (show 0 < r.1.1 ∧ 0 < r.1.2 from hr.1).2 hr.2.le
    have hm : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => r.2 * ((Real.exp (2 * r.1.1 - 2 * r.1.2) : ℝ) : ℂ)) :=
      contDiff_snd.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop)))
    exact hm.contDiffAt.congr_of_eventuallyEq heq
  · have hS' : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => lineNeckRescale G Gi q.1.1 q.1.2 q.2) ((2 * A, 2 * A'), -logNorm ζ) :=
      (isSmoothDiffeomorphFamily_lineNeckRescale h).contDiffOn_map.contDiffAt ((isOpen_positiveQuadrant.prod isOpen_univ).mem_nhds
        ⟨⟨show 0 < 2 * A by linarith, show 0 < 2 * A' by linarith⟩, trivial⟩)
    have hlg : ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => logNorm r.2) ((A, A'), ζ) :=
      ContDiffAt.comp (f := fun r : (ℝ × ℝ) × ℂ => r.2) (g := fun z : ℂ => Real.log ‖z‖) _
        ((contDiffAt_norm ℝ hζ).log (norm_ne_zero_iff.mpr hζ)) contDiffAt_snd
    have hl : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => ((2 * r.1.1, 2 * r.1.2) : ℝ × ℝ)) := by fun_prop
    have hg : ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => (((2 * r.1.1, 2 * r.1.2) : ℝ × ℝ), -logNorm r.2))
        ((A, A'), ζ) := hl.contDiffAt.prodMk hlg.neg
    have hN := hS'.comp ((A, A'), ζ) hg
    have e : (fun q : (ℝ × ℝ) × ℂ => radialNeckMap G Gi q.1.1 q.1.2 q.2) = fun r =>
        r.2 * ((Real.exp (-logNorm r.2 - lineNeckRescale G Gi (2 * r.1.1) (2 * r.1.2) (-logNorm r.2)) : ℝ) : ℂ) := rfl
    rw [e]
    exact contDiffAt_snd.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (Real.contDiff_exp.contDiffAt.comp _ (hlg.neg.sub hN)))

theorem contDiffAt_swap_parameters (q : (ℝ × ℝ) × ℂ) :
    ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => (((r.1.2, r.1.1) : ℝ × ℝ), r.2)) q := by
  have : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℂ => (((r.1.2, r.1.1) : ℝ × ℝ), r.2)) := by fun_prop
  exact this.contDiffAt

theorem isSmoothDiffeomorphFamily_radialNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1) where
  contDiffOn_map := by
    rintro ⟨⟨A, A'⟩, ζ⟩ ⟨⟨h1, h2⟩, -⟩
    exact (contDiffAt_radialNeckRescale h h1 h2 ζ).contDiffWithinAt
  contDiffOn_inv := by
    rintro ⟨⟨A, A'⟩, ζ⟩ ⟨⟨h1, h2⟩, -⟩
    exact (ContDiffAt.comp (f := fun r : (ℝ × ℝ) × ℂ => (((r.1.2, r.1.1) : ℝ × ℝ), r.2)) _
      (contDiffAt_radialNeckRescale h h2 h1 ζ) (contDiffAt_swap_parameters _)).contDiffWithinAt
  left_inv := by
    rintro ⟨A, A'⟩ ⟨h1, h2⟩ x
    exact (radialNeckRescale_trans h h1 h2 h1 x).trans (radialNeckRescale_self h h1 x)
  right_inv := by
    rintro ⟨A, A'⟩ ⟨h1, h2⟩ x
    exact (radialNeckRescale_trans h h2 h1 h2 x).trans (radialNeckRescale_self h h2 x)

theorem contDiffAt_stripNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (ζ : ℂ) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => stripNeckRescale G Gi q.1.1 q.1.2 q.2) ((A, A'), ζ) := by
  have hP : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => periodicNeckRescale G Gi q.1.1 q.1.2 q.2) ((A, A'), ζ.re) :=
    (isSmoothDiffeomorphFamily_periodicNeckRescale h).contDiffOn_map.contDiffAt ((isOpen_positiveQuadrant.prod isOpen_univ).mem_nhds ⟨⟨hA, hA'⟩, trivial⟩)
  have hg : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1, q.2.re)) ((A, A'), ζ) :=
    contDiffAt_fst.prodMk (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have e : (fun q : (ℝ × ℝ) × ℂ => stripNeckRescale G Gi q.1.1 q.1.2 q.2) =
      fun q => ((periodicNeckRescale G Gi q.1.1 q.1.2 q.2.re : ℝ) : ℂ) + ((q.2.im : ℝ) : ℂ) * I := rfl
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (ContDiffAt.comp (f := fun q : (ℝ × ℝ) × ℂ => (q.1, q.2.re)) _ hP hg)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)).mul contDiffAt_const)

theorem isSmoothDiffeomorphFamily_stripNeckRescale [Fact NeckRescaleProperties] (h : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => stripNeckRescale G Gi p.1 p.2) (fun p => stripNeckRescale G Gi p.2 p.1) where
  contDiffOn_map := by
    rintro ⟨⟨A, A'⟩, ζ⟩ ⟨⟨h1, h2⟩, -⟩
    exact (contDiffAt_stripNeckRescale h h1 h2 ζ).contDiffWithinAt
  contDiffOn_inv := by
    rintro ⟨⟨A, A'⟩, ζ⟩ ⟨⟨h1, h2⟩, -⟩
    exact (ContDiffAt.comp (f := fun r : (ℝ × ℝ) × ℂ => (((r.1.2, r.1.1) : ℝ × ℝ), r.2)) _
      (contDiffAt_stripNeckRescale h h2 h1 ζ) (contDiffAt_swap_parameters _)).contDiffWithinAt
  left_inv := by
    rintro ⟨A, A'⟩ ⟨h1, h2⟩ x
    exact (stripNeckRescale_trans h h1 h2 h1 x).trans (stripNeckRescale_self h h1 x)
  right_inv := by
    rintro ⟨A, A'⟩ ⟨h1, h2⟩ x
    exact (stripNeckRescale_trans h h2 h1 h2 x).trans (stripNeckRescale_self h h2 x)

end MonopoleEquations.RadialNeckRescale

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.RadialNeckRescale

theorem neckRescaleProperties [Fact NeckRescaleProperties] : NeckRescalingFamilyProperties := by
  intro G Gi h
  refine ⟨isSmoothDiffeomorphFamily_lineNeckRescale h, isSmoothDiffeomorphFamily_periodicNeckRescale h, isSmoothDiffeomorphFamily_radialNeckRescale h, isSmoothDiffeomorphFamily_stripNeckRescale h, ?_⟩
  intro A A' hA hA'
  refine ⟨fun A'' hA'' => ⟨fun x => neckRescale_trans h A A' hA hA' A'' hA'' x,
      fun ζ => radialNeckRescale_trans h hA hA' hA'' ζ⟩, fun x => neckRescale_spec h A A' hA hA' x, fun ζ =>
    ⟨radialNeckRescale_self h hA ζ, radialNeckRescale_neg_conj A A' ζ, radialNeckRescale_neg A A' ζ,
      fun hζ => ⟨radialNeckRescale_ne_zero hζ, neg_logNorm_radialNeckRescale hζ, unitVector_mul_exp _ _⟩,
      fun hz => radialNeckRescale_eq_self_of_exp_le_norm h hA hA' hz, fun hz => radialNeckRescale_eq_mul_exp_of_norm_le h hA hA' hz⟩⟩

instance instFactBaseNeckRescaleProperties [Fact NeckRescaleProperties] : Fact NeckRescalingFamilyProperties := ⟨neckRescaleProperties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
