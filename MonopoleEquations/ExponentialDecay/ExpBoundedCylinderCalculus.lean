import MonopoleEquations.RadialAndCylinderGauges.CylinderChartDecay
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

theorem natCast_le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

section
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen {V : Set ℂ} (hV : IsOpen V) {y : ℂ} (hy : y ∈ V) (j : ℕ) (f : ℂ → A) :
    iteratedFDeriv ℝ j f y = iteratedFDerivWithin ℝ j f V y :=
  (iteratedFDerivWithin_of_isOpen j hV hy).symm

theorem CylinderDerivBound.nonneg {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (j : ℕ) : 0 ≤ C j := by
  have h1 := h j (s₀ : ℂ) (by simp)
  have h2 : 0 ≤ iteratedFDerivNorm j f (s₀ : ℂ) := norm_nonneg _
  by_contra hc
  push Not at hc
  have := mul_neg_of_neg_of_pos hc (Real.exp_pos (a * (s₀ : ℂ).re))
  linarith

theorem CylinderDerivBound.mono_bound {a s₀ : ℝ} {C C' : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (hC : ∀ j, C j ≤ C' j) : ExpBoundedOnLeftHalfPlane a s₀ C' f :=
  fun j w hw => (h j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)

theorem CylinderDerivBound.mono_exponent {a a' s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (ha : a' ≤ a)
    (hs : s₀ ≤ 0) : ExpBoundedOnLeftHalfPlane a' s₀ C f := by
  intro j w hw
  refine (h j w hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (CylinderDerivBound.nonneg h j))
  nlinarith

theorem CylinderDerivBound.mono_edge {a s₀ s₀' : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (hs : s₀' ≤ s₀) :
    ExpBoundedOnLeftHalfPlane a s₀' C f := fun j w hw => h j w (hw.trans hs)

theorem CylinderDerivBound.congr_of_eventuallyEq {a s₀ : ℝ} {C : ℕ → ℝ} {f g : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (he : ∀ w : ℂ, w.re ≤ s₀ → g =ᶠ[𝓝 w] f) : ExpBoundedOnLeftHalfPlane a s₀ C g := by
  intro j w hw
  have := ((he w hw).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  show ‖iteratedFDeriv ℝ j g w‖ ≤ _
  rw [this]
  exact h j w hw

def cumulativeAbsSum (C : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), |C i|

theorem monotone_cumulativeAbsSum (C : ℕ → ℝ) : Monotone (cumulativeAbsSum C) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => abs_nonneg _)

theorem le_cumulativeAbsSum (C : ℕ → ℝ) (j : ℕ) : C j ≤ cumulativeAbsSum C j :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

theorem CylinderDerivBound.extend_of_strip_bound {a s' s₀ : ℝ} {C M : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s' C f)
    (hM : ∀ j, ∀ w : ℂ, s' ≤ w.re → w.re ≤ s₀ → iteratedFDerivNorm j f w ≤ M j) :
    ExpBoundedOnLeftHalfPlane a s₀ (fun j => max (C j) (|M j| * Real.exp (|a| * (|s'| + |s₀|)))) f := by
  intro j w hw
  rcases le_total w.re s' with h1 | h1
  · exact (h j w h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (hM j w h1 hw).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have hr : |w.re| ≤ |s'| + |s₀| := abs_le.2 ⟨by linarith [neg_abs_le s', abs_nonneg s₀],
      by linarith [le_abs_self s₀, abs_nonneg s']⟩
    have : |a * w.re| ≤ |a| * (|s'| + |s₀|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg a)
    linarith [neg_abs_le (a * w.re)]

theorem exists_iteratedFDerivNorm_le_of_translate_mem_compact {f : ℂ → A} {U K S : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hS : ∀ w ∈ S, ∃ t : ℂ, w + t ∈ K ∧ ∀ x, f (x + t) = f x) (j : ℕ) :
    ∃ M, ∀ w ∈ S, iteratedFDerivNorm j f w ≤ M := by
  have hc : ContinuousOn (iteratedFDeriv ℝ j f) U := by
    have := hf.continuousOn_iteratedFDerivWithin (natCast_le_infty j) hU.uniqueDiffOn
    exact this.congr fun x hx => iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hU hx j f
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨M, fun w hw => ?_⟩
  obtain ⟨t, ht, hft⟩ := hS w hw
  have e : iteratedFDeriv ℝ j f w = iteratedFDeriv ℝ j f (w + t) := by
    rw [← iteratedFDeriv_comp_add_right]
    congr 1
    funext x
    exact (hft x).symm
  show ‖_‖ ≤ M
  rw [e]
  exact hM _ ht

theorem exists_iteratedFDerivNorm_le_on_strip_of_periodic {f : ℂ → A} {U : Set ℂ} {a b p : ℝ} (hp : 0 < p) (hU : IsOpen U)
    (hsub : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hper : ∀ x, f (x + p * Complex.I) = f x) (j : ℕ) :
    ∃ M, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → iteratedFDerivNorm j f w ≤ M := by
  let K := (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) '' (Icc a b ×ˢ Icc 0 p)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    exact hsub _ (by simpa using h1.1) (by simpa using h1.2)
  have hP : Function.Periodic f (p * Complex.I) := hper
  obtain ⟨M, hM⟩ := exists_iteratedFDerivNorm_le_of_translate_mem_compact hU hK hKU hf (S := {w | a ≤ w.re ∧ w.re ≤ b}) (fun w hw => by
    refine ⟨-(((⌊w.im / p⌋ : ℤ) : ℂ) * (p * Complex.I)),
      ⟨(w.re, w.im - ⌊w.im / p⌋ * p), ⟨hw, ?_, ?_⟩, ?_⟩, fun x => ?_⟩
    · have h1 := Int.floor_le (w.im / p)
      have : (⌊w.im / p⌋ : ℝ) * p ≤ w.im := by rwa [le_div_iff₀ hp] at h1
      simp only
      linarith
    · have h1 := Int.lt_floor_add_one (w.im / p)
      have : w.im < ((⌊w.im / p⌋ : ℝ) + 1) * p := by rwa [div_lt_iff₀ hp] at h1
      simp only
      nlinarith
    · apply Complex.ext <;> simp <;> ring
    · rw [← sub_eq_add_neg]; exact hP.sub_int_mul_eq _) j
  exact ⟨M, fun w h1 h2 => hM w ⟨h1, h2⟩⟩

theorem exists_iteratedFDerivNorm_le_of_im_periodic {f : ℂ → A} {p : ℝ} (hp : 0 < p) (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x, f (x + p * Complex.I) = f x) (hre : ∀ (x : ℂ) (r : ℝ), f (x + r) = f x) (j : ℕ) :
    ∃ M, ∀ w, iteratedFDerivNorm j f w ≤ M := by
  obtain ⟨M, hM⟩ := exists_iteratedFDerivNorm_le_on_strip_of_periodic (a := 0) (b := 0) hp isOpen_univ (fun _ _ _ => mem_univ _)
    hf.contDiffOn hper j
  refine ⟨M, fun w => ?_⟩
  have e : iteratedFDeriv ℝ j f w = iteratedFDeriv ℝ j f (w + ((-w.re : ℝ) : ℂ)) := by
    rw [← iteratedFDeriv_comp_add_right]
    congr 1
    funext x
    exact (hre x _).symm
  show ‖_‖ ≤ M
  rw [e]
  exact hM _ (by simp) (by simp)
end

section
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

def IsOpenSupersetOfLeftHalfPlane (U : Set ℂ) (s₀ : ℝ) : Prop := IsOpen U ∧ ∀ w : ℂ, w.re ≤ s₀ → w ∈ U

def SmoothAndExpBounded (U : Set ℂ) (a s₀ : ℝ) (f : ℂ → A) : Prop := ContDiffOn ℝ ∞ f U ∧ ∃ C, ExpBoundedOnLeftHalfPlane a s₀ C f

variable {U : Set ℂ} {s₀ : ℝ}

theorem SmoothAndExpBounded.add {a : ℝ} {f g : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hf : SmoothAndExpBounded U a s₀ f) (hg : SmoothAndExpBounded U a s₀ g) :
    SmoothAndExpBounded U a s₀ (fun w => f w + g w) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, C', hC'⟩ := hg
  refine ⟨hf.add hg, fun j => C j + C' j, fun j w hw => ?_⟩
  have hy := hA.2 w hw
  have e1 : ContDiffAt ℝ j f w := (hf.contDiffAt (hA.1.mem_nhds hy)).of_le (natCast_le_infty j)
  have e2 : ContDiffAt ℝ j g w := (hg.contDiffAt (hA.1.mem_nhds hy)).of_le (natCast_le_infty j)
  show ‖iteratedFDeriv ℝ j (fun w => f w + g w) w‖ ≤ _
  rw [show (fun w => f w + g w) = f + g from rfl, iteratedFDeriv_add_apply e1 e2, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC j w hw) (hC' j w hw))

theorem SmoothAndExpBounded.clm_apply {a : ℝ} {f : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (L : A →L[ℝ] B) (hf : SmoothAndExpBounded U a s₀ f) :
    SmoothAndExpBounded U a s₀ (fun w => L (f w)) := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨L.contDiff.comp_contDiffOn hf, fun j => ‖L‖ * C j, fun j w hw => ?_⟩
  have hy := hA.2 w hw
  have h1 := L.norm_iteratedFDerivWithin_comp_left (hf w hy) hA.1.uniqueDiffOn hy (natCast_le_infty j)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy, ← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hC j w hw) (norm_nonneg _))

theorem SmoothAndExpBounded.neg {a : ℝ} {f : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hf : SmoothAndExpBounded U a s₀ f) :
    SmoothAndExpBounded U a s₀ (fun w => -f w) := by
  simpa using hf.clm_apply hA (-ContinuousLinearMap.id ℝ A)

theorem SmoothAndExpBounded.sub {a : ℝ} {f g : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hf : SmoothAndExpBounded U a s₀ f) (hg : SmoothAndExpBounded U a s₀ g) :
    SmoothAndExpBounded U a s₀ (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hA (hg.neg hA)

theorem SmoothAndExpBounded.bilinear_apply {a b c : ℝ} {f : ℂ → A} {g : ℂ → B} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (L : A →L[ℝ] B →L[ℝ] D)
    (hf : SmoothAndExpBounded U a s₀ f) (hg : SmoothAndExpBounded U b s₀ g) (hc : a + b = c) : SmoothAndExpBounded U c s₀ (fun w => L (f w) (g w)) := by
  subst hc
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, C', hC'⟩ := hg
  refine ⟨L.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg),
    fun j => ‖L‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i * C' (j - i), fun j w hw => ?_⟩
  have hy := hA.2 w hw
  have k1 := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hA.1.uniqueDiffOn hy (natCast_le_infty j)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy] at k1
  refine k1.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg _)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy, ← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy]
  have a1 := hC i w hw
  have a2 := hC' (j - i) w hw
  have n1 := CylinderDerivBound.nonneg hC i
  have hch : (0 : ℝ) ≤ (j.choose i : ℝ) := by positivity
  have e : Real.exp ((a + b) * w.re) = Real.exp (a * w.re) * Real.exp (b * w.re) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f w‖ * ‖iteratedFDeriv ℝ (j - i) g w‖
      ≤ (j.choose i : ℝ) * (C i * Real.exp (a * w.re)) * (C' (j - i) * Real.exp (b * w.re)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a1 hch) a2 (norm_nonneg _)
          (mul_nonneg hch (mul_nonneg n1 (Real.exp_pos _).le))
    _ = _ := by ring

theorem SmoothAndExpBounded.mono {a a' : ℝ} {f : ℂ → A} (hf : SmoothAndExpBounded U a s₀ f) (ha : a' ≤ a) (hs : s₀ ≤ 0) :
    SmoothAndExpBounded U a' s₀ f :=
  ⟨hf.1, hf.2.elim fun C hC => ⟨C, CylinderDerivBound.mono_exponent hC ha hs⟩⟩

theorem SmoothAndExpBounded.congr_of_eqOn {a : ℝ} {f g : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hf : SmoothAndExpBounded U a s₀ f)
    (he : ∀ w ∈ U, g w = f w) : SmoothAndExpBounded U a s₀ g :=
  ⟨hf.1.congr he, hf.2.elim fun C hC => ⟨C, CylinderDerivBound.congr_of_eventuallyEq hC fun w hw =>
    Filter.eventually_of_mem (hA.1.mem_nhds (hA.2 w hw)) he⟩⟩

theorem SmoothAndExpBounded.const (c : A) : SmoothAndExpBounded U 0 s₀ (fun _ => c) := by
  refine ⟨contDiffOn_const, fun _ => ‖c‖, fun j w _ => ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · show ‖iteratedFDeriv ℝ j (fun _ => c) w‖ ≤ ‖c‖
    rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem SmoothAndExpBounded.fderiv_apply_const {a : ℝ} {f : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hf : SmoothAndExpBounded U a s₀ f) (v : ℂ) :
    SmoothAndExpBounded U a s₀ (fun w => fderiv ℝ f w v) := by
  obtain ⟨hf, C, hC⟩ := hf
  have hd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ f w) U := hf.fderiv_of_isOpen hA.1 (by simp)
  have hL : SmoothAndExpBounded U a s₀ (fun w => fderiv ℝ f w) := by
    refine ⟨hd, fun j => C (j + 1), fun j w hw => ?_⟩
    show ‖iteratedFDeriv ℝ j (fun w => fderiv ℝ f w) w‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]; exact hC (j + 1) w hw
  simpa using hL.clm_apply hA (ContinuousLinearMap.apply ℝ A v)

theorem SmoothAndExpBounded.contDiff_comp [FiniteDimensional ℝ A] {g : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hg : SmoothAndExpBounded U 0 s₀ g) (F : A → B)
    (hF : ContDiff ℝ ∞ F) : SmoothAndExpBounded U 0 s₀ (fun w => F (g w)) := by
  obtain ⟨hg, C, hC⟩ := hg
  refine ⟨hF.comp_contDiffOn hg, ?_⟩
  have hK : IsCompact (Metric.closedBall (0 : A) (C 0)) := isCompact_closedBall _ _
  have hb : ∀ i : ℕ, ∃ M, ∀ x ∈ Metric.closedBall (0 : A) (C 0), ‖iteratedFDeriv ℝ i F x‖ ≤ M :=
    fun i => hK.exists_bound_of_continuousOn (hF.continuous_iteratedFDeriv (natCast_le_infty i)).continuousOn
  choose M hM using hb
  refine ⟨fun j => (j.factorial : ℝ) * (∑ i ∈ Finset.range (j + 1), |M i|) *
    (1 + ∑ i ∈ Finset.range (j + 1), |C i|) ^ j, fun j w hw => ?_⟩
  have hy := hA.2 w hw
  have hgw : g w ∈ Metric.closedBall (0 : A) (C 0) := by
    have := hC 0 w hw
    simp only [zero_mul, Real.exp_zero, mul_one, iteratedFDerivNorm, norm_iteratedFDeriv_zero] at this
    simpa using this
  simp only [zero_mul, Real.exp_zero, mul_one]
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := F) (f := g) (s := U) (t := univ)
    (n := j) hF.contDiffOn hg (natCast_le_infty j) uniqueDiffOn_univ hA.1.uniqueDiffOn (mapsTo_univ _ _) hy
    (C := ∑ i ∈ Finset.range (j + 1), |M i|) (D := 1 + ∑ i ∈ Finset.range (j + 1), |C i|) ?_ ?_
  · rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy] at key; exact key
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    exact (hM i _ hgw).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  · intro i hi1 hi2
    rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen hA.1 hy]
    have h1 : ‖iteratedFDeriv ℝ i g w‖ ≤ |C i| := by
      have := hC i w hw
      simp only [zero_mul, Real.exp_zero, mul_one] at this
      exact this.trans (le_abs_self _)
    have h2 : |C i| ≤ ∑ i ∈ Finset.range (j + 1), |C i| := Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    have h3 : 0 ≤ ∑ i ∈ Finset.range (j + 1), |C i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖iteratedFDeriv ℝ i g w‖ ≤ 1 + ∑ i ∈ Finset.range (j + 1), |C i| := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by omega)

theorem SmoothAndExpBounded.exp_mul_re (k : ℝ) : SmoothAndExpBounded U k s₀ (fun w : ℂ => Real.exp (k * w.re)) := by
  have hF : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (k * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine ⟨(hF.comp Complex.reCLM.contDiff).contDiffOn, fun j => |k| ^ j, fun j w _ => ?_⟩
  have e : (fun w : ℂ => Real.exp (k * w.re)) = (fun t : ℝ => Real.exp (k * t)) ∘ Complex.reCLM := by
    funext w; simp
  show ‖iteratedFDeriv ℝ j (fun w : ℂ => Real.exp (k * w.re)) w‖ ≤ _
  rw [e, Complex.reCLM.iteratedFDeriv_comp_right hF w (natCast_le_infty j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  simp [Complex.reCLM_norm, Real.norm_eq_abs, abs_mul, abs_pow]

theorem SmoothAndExpBounded.of_expBoundedOnLeftHalfPlane_of_periodic {a s' p : ℝ} {f : ℂ → A} (hA : IsOpenSupersetOfLeftHalfPlane U s₀) (hp : 0 < p) (hf : ContDiffOn ℝ ∞ f U)
    (hper : ∀ x, f (x + p * Complex.I) = f x) (h : ∃ C, ExpBoundedOnLeftHalfPlane a s' C f) : SmoothAndExpBounded U a s₀ f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨hf, ?_⟩
  by_cases hs : s' ≤ s₀
  · choose M hM using fun j => exists_iteratedFDerivNorm_le_on_strip_of_periodic (a := s') (b := s₀) hp hA.1 (fun w _ h2 => hA.2 w h2) hf hper j
    exact ⟨_, CylinderDerivBound.extend_of_strip_bound hC hM⟩
  · exact ⟨C, CylinderDerivBound.mono_edge hC (by linarith)⟩

theorem PuncturedDiscDerivBound.mono {a : ℝ} {j : ℕ} {C C' : ℝ} {f : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') :
    ScaledDerivBoundNearOrigin a j C' f := fun z hz hz1 =>
  (h z hz hz1).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))

theorem PuncturedDiscDerivBound.congr_of_eventuallyEq {a : ℝ} {j : ℕ} {C : ℝ} {f g : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f)
    (he : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → g =ᶠ[𝓝 z] f) : ScaledDerivBoundNearOrigin a j C g := by
  intro z hz hz1
  have := ((he z hz hz1).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  show ‖z‖ ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ _
  rw [this]; exact h z hz hz1

theorem PuncturedDiscDerivBound.add {a : ℝ} {j : ℕ} {C C' : ℝ} {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hg : ContDiffOn ℝ ∞ g puncturedPlane) (h1 : ScaledDerivBoundNearOrigin a j C f) (h2 : ScaledDerivBoundNearOrigin a j C' g) :
    ScaledDerivBoundNearOrigin a j (C + C') (fun z => f z + g z) := by
  intro z hz hz1
  have hO : puncturedPlane ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
  have e1 : ContDiffAt ℝ j f z := (hf.contDiffAt hO).of_le (natCast_le_infty j)
  have e2 : ContDiffAt ℝ j g z := (hg.contDiffAt hO).of_le (natCast_le_infty j)
  show ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (fun w => f w + g w) z‖ ≤ _
  rw [show (fun w => f w + g w) = f + g from rfl, iteratedFDeriv_add_apply e1 e2, add_mul]
  calc _ ≤ ‖z‖ ^ j * (‖iteratedFDeriv ℝ j f z‖ + ‖iteratedFDeriv ℝ j g z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (h1 z hz hz1) (h2 z hz hz1)

theorem PuncturedDiscDerivBound.exists_of_eq_zero_near_origin {F : ℂ → A} (hF : ContDiffOn ℝ ∞ F puncturedPlane) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h0 : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → F z = 0) (a : ℝ) (j : ℕ) : ∃ C, ScaledDerivBoundNearOrigin a j C F := by
  let K := Metric.closedBall (0 : ℂ) 1 ∩ {z | ρ ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ puncturedPlane := fun z hz h => by
    have : z = 0 := h
    have := hz.2; simp_all; linarith
  have hc : ContinuousOn (iteratedFDeriv ℝ j F) puncturedPlane := by
    have := hF.continuousOn_iteratedFDerivWithin (natCast_le_infty j) isOpen_compl_singleton.uniqueDiffOn
    exact this.congr fun x hx => iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen isOpen_compl_singleton hx j F
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
  have hρa : 0 < ρ ^ |a| := Real.rpow_pos_of_pos hρ _
  refine ⟨max M 0 / ρ ^ |a|, fun z hz hz1 => ?_⟩
  rcases lt_or_ge ‖z‖ ρ with h | h
  · have e : F =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem
      ((Metric.isOpen_ball.inter isOpen_compl_singleton).mem_nhds
        (show z ∈ Metric.ball (0 : ℂ) ρ ∩ {0}ᶜ from ⟨by simpa using h, hz⟩))
      (fun x hx => by
        have h1 : x ∈ Metric.ball (0 : ℂ) ρ := hx.1
        have h2 : x ≠ 0 := hx.2
        exact h0 x h2 (by simpa using h1))
    have : iteratedFDeriv ℝ j F z = 0 := by
      rw [(e.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]; simp
    show ‖z‖ ^ j * ‖iteratedFDeriv ℝ j F z‖ ≤ _
    rw [this, norm_zero, mul_zero]
    exact mul_nonneg (div_nonneg (le_max_right _ _) hρa.le) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hzK : z ∈ K := ⟨by simpa using hz1, h⟩
    have h1 : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
    have h2 : ρ ^ |a| ≤ ‖z‖ ^ a := by
      rcases le_or_gt 0 a with ha | ha
      · rw [abs_of_nonneg ha]; exact Real.rpow_le_rpow hρ.le h ha
      · exact (Real.rpow_le_one hρ.le hρ1 (abs_nonneg a)).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 hz) hz1 ha.le)
    calc ‖z‖ ^ j * iteratedFDerivNorm j F z ≤ 1 * max M 0 :=
          mul_le_mul h1 ((hM z hzK).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
      _ = max M 0 / ρ ^ |a| * ρ ^ |a| := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_max_right _ _) hρa.le)

theorem expBoundedOnLeftHalfPlane_comp_exp_of_scaledDerivBound [h : Fact CylinderChartProperties] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) {a : ℝ}
    (hT : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) : ∃ C, ExpBoundedOnLeftHalfPlane a 0 C (fun w => f (Complex.exp w)) := by
  choose C hC using hT
  obtain ⟨K, hK⟩ := h.out.2.2 a
  exact ⟨_, (hK A f (cumulativeAbsSum C) hf (monotone_cumulativeAbsSum C)).1 fun j => PuncturedDiscDerivBound.mono (hC j) (le_cumulativeAbsSum C j)⟩

theorem scaledDerivBoundNearOrigin_of_expBounded_comp_exp [h : Fact CylinderChartProperties] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) {a : ℝ} {C : ℕ → ℝ}
    (hC : ExpBoundedOnLeftHalfPlane a 0 C (fun w => f (Complex.exp w))) : ∀ j, ∃ C', ScaledDerivBoundNearOrigin a j C' f := by
  obtain ⟨K, hK⟩ := h.out.2.2 a
  exact fun j => ⟨_, (hK A f (cumulativeAbsSum C) hf (monotone_cumulativeAbsSum C)).2 (CylinderDerivBound.mono_bound hC (le_cumulativeAbsSum C)) j⟩
end
end CylinderExpBoundedPotentials
end MonopoleEquations
