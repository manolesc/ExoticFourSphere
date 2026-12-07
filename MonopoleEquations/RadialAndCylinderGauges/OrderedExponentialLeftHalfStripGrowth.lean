import MonopoleEquations.RadialAndCylinderGauges.GaugeAlgebraStarAdjoint
open scoped ContDiff Topology Quaternion
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential
open PlanarFieldEquations

def leftHalfPlane (s₁ : ℝ) : Set ℂ := {w | w.re < s₁}
def leftHalfStripAround (S θ : ℝ) : Set ℂ := {w : ℂ | w.re < S} ∩ {w : ℂ | θ - 1 < w.im} ∩ {w : ℂ | w.im < θ + 1}
def toAmbientAlgebraAt (a : ℂ → GaugeAlgebra) (w : ℂ) : GaugeAmbientAlgebra 2 2 := InfinitesimalGaugeAlgebra.toGaugeAlgebra (a w)

lemma isOpen_leftHalfPlane (s₁ : ℝ) : IsOpen (leftHalfPlane s₁) := isOpen_lt Complex.continuous_re continuous_const
lemma isOpen_leftHalfStripAround (S θ : ℝ) : IsOpen (leftHalfStripAround S θ) :=
  ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)).inter
    (isOpen_lt Complex.continuous_im continuous_const)
lemma convex_leftHalfStripAround (S θ : ℝ) : Convex ℝ (leftHalfStripAround S θ) :=
  Convex.inter (Convex.inter (convex_halfSpace_re_lt S) (convex_halfSpace_im_gt _)) (convex_halfSpace_im_lt _)
lemma isClosedUnderLeftTranslation_leftHalfStripAround (S θ : ℝ) : IsClosedUnderLeftTranslation (leftHalfStripAround S θ) := by
  intro w hw t ht
  simp only [leftHalfStripAround, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero] at hw ⊢
  exact ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
lemma isClosedUnderLeftTranslation_setOf_re_lt (s₀ : ℝ) : IsClosedUnderLeftTranslation {w : ℂ | w.re < s₀} := by
  intro w hw t ht
  simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hw ⊢
  linarith

variable {s₀ s₁ ε : ℝ} {a : ℂ → GaugeAlgebra} {C : ℕ → ℝ}

lemma contDiffOn_toAmbientAlgebraAt (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) : ContDiffOn ℝ ∞ (toAmbientAlgebraAt a) (leftHalfPlane s₁) :=
  InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn ha

lemma norm_iteratedFDeriv_toAmbientAlgebraAt_le (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) {x : ℂ} (hx : x ∈ leftHalfPlane s₁) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (toAmbientAlgebraAt a) x‖ ≤ ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * ‖iteratedFDeriv ℝ j a x‖ := by
  have h := InfinitesimalGaugeAlgebra.toGaugeAlgebra.norm_iteratedFDerivWithin_comp_left (ha x hx) (isOpen_leftHalfPlane s₁).uniqueDiffOn hx
    (n := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j (isOpen_leftHalfPlane s₁) hx,
    iteratedFDerivWithin_of_isOpen j (isOpen_leftHalfPlane s₁) hx] at h
  exact h

lemma norm_iteratedFDeriv_toAmbientAlgebraAt_le_exp_of_re_lt (hs : s₀ < s₁) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) :
    ∀ j, ∀ x ∈ {w : ℂ | w.re < s₀}, ‖iteratedFDeriv ℝ j (toAmbientAlgebraAt a) x‖ ≤
      (‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * C j) * Real.exp (ε * x.re) := by
  intro j x hx
  have hxH : x ∈ leftHalfPlane s₁ := by simp only [leftHalfPlane, mem_ofPred_eq] at hx ⊢; linarith
  refine (norm_iteratedFDeriv_toAmbientAlgebraAt_le ha hxH j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j x (le_of_lt hx)) (norm_nonneg _)

lemma exists_iteratedFDeriv_bound_on_leftHalfStripAround (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) {S θ : ℝ}
    (hS : S < s₁) : ∃ K : ℕ → ℝ, ∀ j, ∀ x ∈ leftHalfStripAround S θ,
      ‖iteratedFDeriv ℝ j (toAmbientAlgebraAt a) x‖ ≤ K j * Real.exp (ε * x.re) := by
  set Kc : Set ℂ := (Icc s₀ S) ×ℂ (Icc (θ - 1) (θ + 1)) with hKc
  have hK : IsCompact Kc := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : Kc ⊆ leftHalfPlane s₁ := by
    intro x hx
    rw [hKc, Complex.mem_reProdIm] at hx
    simp only [leftHalfPlane, mem_ofPred_eq]; linarith [hx.1.2]
  have hcont : ∀ j, ContinuousOn (fun x => iteratedFDeriv ℝ j (toAmbientAlgebraAt a) x) (leftHalfPlane s₁) := fun j =>
    ((contDiffOn_toAmbientAlgebraAt ha).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      (isOpen_leftHalfPlane s₁).uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen j (isOpen_leftHalfPlane s₁) hx).symm
  choose N hN using fun j => hK.exists_bound_of_continuousOn ((hcont j).mono hsub)
  set L := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖
  refine ⟨fun j => L * |C j| + |N j| * Real.exp (-(ε * s₀)), fun j x hx => ?_⟩
  have hxH : x ∈ leftHalfPlane s₁ := by
    simp only [leftHalfStripAround, leftHalfPlane, mem_inter_iff, mem_ofPred_eq] at hx ⊢; linarith [hx.1.1]
  have hL : 0 ≤ L := norm_nonneg _
  have he := Real.exp_pos (ε * x.re)
  have hNe : 0 ≤ |N j| * Real.exp (-(ε * s₀)) * Real.exp (ε * x.re) := by positivity
  by_cases hx0 : x.re ≤ s₀
  · have h1 := (norm_iteratedFDeriv_toAmbientAlgebraAt_le ha hxH j).trans (mul_le_mul_of_nonneg_left (hC j x hx0) hL)
    have h2 : L * (C j * Real.exp (ε * x.re)) ≤ L * (|C j| * Real.exp (ε * x.re)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) he.le) hL
    nlinarith
  · have hxK : x ∈ Kc := by
      rw [hKc, Complex.mem_reProdIm]
      simp only [leftHalfStripAround, mem_inter_iff, mem_ofPred_eq] at hx
      exact ⟨⟨by linarith, hx.1.1.le⟩, ⟨hx.1.2.le, hx.2.le⟩⟩
    have e1 : 1 ≤ Real.exp (-(ε * s₀)) * Real.exp (ε * x.re) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h1 : ‖iteratedFDeriv ℝ j (toAmbientAlgebraAt a) x‖ ≤ |N j| := (hN j x hxK).trans (le_abs_self _)
    have h2 : |N j| ≤ |N j| * (Real.exp (-(ε * s₀)) * Real.exp (ε * x.re)) :=
      le_mul_of_one_le_right (abs_nonneg _) e1
    have h3 : 0 ≤ L * |C j| * Real.exp (ε * x.re) := by positivity
    nlinarith

lemma exists_nhds_contDiffOn_orderedExponentialTail_fderiv_eq (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) {w : ℂ}
    (hw : w ∈ leftHalfPlane s₁) : ∃ U, IsOpen U ∧ w ∈ U ∧ U ⊆ leftHalfPlane s₁ ∧ ContDiffOn ℝ ∞ (orderedExponentialTail (toAmbientAlgebraAt a)) U ∧
      ∀ x ∈ U, fderiv ℝ (orderedExponentialTail (toAmbientAlgebraAt a)) x 1 = (1 + orderedExponentialTail (toAmbientAlgebraAt a) x) * toAmbientAlgebraAt a x := by
  have hw' : w.re < s₁ := hw
  set S := (w.re + s₁) / 2 with hSdef
  have hS : S < s₁ := by rw [hSdef]; linarith
  have hsub : leftHalfStripAround S w.im ⊆ leftHalfPlane s₁ := fun x hx => by
    simp only [leftHalfStripAround, leftHalfPlane, mem_inter_iff, mem_ofPred_eq] at hx ⊢; linarith [hx.1.1]
  obtain ⟨K, hK⟩ := exists_iteratedFDeriv_bound_on_leftHalfStripAround (θ := w.im) hε ha hC hS
  have hP := contDiffOn_orderedExponentialTail_and_bounds (isOpen_leftHalfStripAround S w.im) (convex_leftHalfStripAround S w.im) (isClosedUnderLeftTranslation_leftHalfStripAround S w.im)
    (fun x hx => le_of_lt hx.1.1) hε ((contDiffOn_toAmbientAlgebraAt ha).mono hsub) hK
  refine ⟨leftHalfStripAround S w.im, isOpen_leftHalfStripAround S w.im, ?_, hsub, hP.1, hP.2.1⟩
  simp only [leftHalfStripAround, mem_inter_iff, mem_ofPred_eq, hSdef]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma exists_norm_iteratedFDeriv_orderedExponentialTail_le_exp (hs : s₀ < s₁) (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) :
    ∃ C' : ℕ → ℝ, ∀ j, ∀ x : ℂ, x.re < s₀ →
      ‖iteratedFDeriv ℝ j (orderedExponentialTail (toAmbientAlgebraAt a)) x‖ ≤ C' j * Real.exp (ε * x.re) := by
  have hsub : {w : ℂ | w.re < s₀} ⊆ leftHalfPlane s₁ := fun x hx => by
    simp only [leftHalfPlane, mem_ofPred_eq] at hx ⊢; linarith
  have hP := contDiffOn_orderedExponentialTail_and_bounds (S := s₀) (isOpen_lt Complex.continuous_re continuous_const)
    (convex_halfSpace_re_lt s₀) (isClosedUnderLeftTranslation_setOf_re_lt s₀) (fun x hx => le_of_lt hx) hε
    ((contDiffOn_toAmbientAlgebraAt ha).mono hsub) (norm_iteratedFDeriv_toAmbientAlgebraAt_le_exp_of_re_lt hs ha hC)
  choose C' hC' using hP.2.2
  exact ⟨C', fun j x hx => hC' j x hx⟩

lemma exists_expBoundedOnLeftHalfPlane_orderedExponentialTail (hs : s₀ < s₁) (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) :
    ∃ C', ExpBoundedOnLeftHalfPlane ε s₀ C' (orderedExponentialTail (toAmbientAlgebraAt a)) := by
  obtain ⟨C', hC'⟩ := exists_norm_iteratedFDeriv_orderedExponentialTail_le_exp hs hε ha hC
  refine ⟨C', fun j w hw => ?_⟩
  have hwH : w ∈ leftHalfPlane s₁ := by simp only [leftHalfPlane, mem_ofPred_eq]; linarith
  obtain ⟨U, hU, hwU, -, hFU, -⟩ := exists_nhds_contDiffOn_orderedExponentialTail_fderiv_eq hε ha hC hwH
  have hca : ContinuousAt (fun x => iteratedFDeriv ℝ j (orderedExponentialTail (toAmbientAlgebraAt a)) x) w :=
    (hFU.contDiffAt (hU.mem_nhds hwU)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)
  have ht : Tendsto (fun t : ℝ => w + (t:ℂ)) (𝓝[<] 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => w + (t:ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := hca.norm.tendsto.comp ht
  have hc2 : Continuous fun t : ℝ => C' j * Real.exp (ε * (w.re + t)) := by fun_prop
  have h2 : Tendsto (fun t : ℝ => C' j * Real.exp (ε * (w.re + t))) (𝓝[<] 0)
      (𝓝 (C' j * Real.exp (ε * w.re))) := by
    simpa using (hc2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < 0 := ht
  have := hC' j (w + t) (by simp; linarith)
  simpa using this

lemma hasDerivAt_orderedExponentialTail_add_real (hε : 0 < ε) (ha : ContDiffOn ℝ ∞ a (leftHalfPlane s₁)) (hC : ExpBoundedOnLeftHalfPlane ε s₀ C a) {w : ℂ} {t : ℝ}
    (hwt : w + (t:ℂ) ∈ leftHalfPlane s₁) : HasDerivAt (fun t : ℝ => orderedExponentialTail (toAmbientAlgebraAt a) (w + t))
      ((1 + orderedExponentialTail (toAmbientAlgebraAt a) (w + t)) * toAmbientAlgebraAt a (w + t)) t := by
  obtain ⟨U, hU, hxU, -, hFU, hode⟩ := exists_nhds_contDiffOn_orderedExponentialTail_fderiv_eq hε ha hC hwt
  have hd : HasFDerivAt (orderedExponentialTail (toAmbientAlgebraAt a)) (fderiv ℝ (orderedExponentialTail (toAmbientAlgebraAt a)) (w + t)) (w + t) :=
    ((hFU.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => w + (s:ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_add w
  have := hd.comp_hasDerivAt t hl
  rw [hode _ hxU] at this
  simpa [Function.comp_def] using this

end LeftRayOrderedExponential
end MonopoleEquations
