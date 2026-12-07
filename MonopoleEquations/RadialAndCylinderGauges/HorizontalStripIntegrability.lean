import Mathlib
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialStripIntegrability

def openHorizontalStrip (a b : ℝ) : Set ℂ := {w | a < w.im ∧ w.im < b}

lemma measurableSet_openHorizontalStrip (a b : ℝ) : MeasurableSet (openHorizontalStrip a b) :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    (measurableSet_lt Complex.measurable_im measurable_const)

lemma volume_setOf_im_eq (b : ℝ) : volume {w : ℂ | w.im = b} = 0 := by
  have h : {w : ℂ | w.im = b} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {b}) := by
    ext w; simp [Complex.measurableEquivRealProd_apply]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton b)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma integrableOn_iff_of_subset_union_horizontalLine {f : ℂ → ℝ} {s t : Set ℂ} {b : ℝ} (h1 : s ⊆ t) (h2 : t ⊆ s ∪ {w : ℂ | w.im = b}) :
    IntegrableOn f s ↔ IntegrableOn f t := by
  constructor
  · intro h
    exact (h.union (IntegrableOn.of_measure_zero (volume_setOf_im_eq b))).mono_set h2
  · intro h; exact h.mono_set h1

lemma integrableOn_strip_iff_and_of_le {F : ℂ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn F (openHorizontalStrip a c) ↔ IntegrableOn F (openHorizontalStrip a b) ∧ IntegrableOn F (openHorizontalStrip b c) := by
  rw [← integrableOn_union]
  refine (integrableOn_iff_of_subset_union_horizontalLine (b := b) ?_ ?_).symm
  · rintro w (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro w ⟨h1, h2⟩
    rcases lt_trichotomy w.im b with h | h | h
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, h2⟩)

lemma integrableOn_strip_iff_shift_pi_of_periodic {F : ℂ → ℝ} (hF : ∀ w, F (w + (Real.pi * Complex.I)) = F w) {a b a' b' : ℝ}
    (ha : a' = a + Real.pi) (hb : b' = b + Real.pi) :
    IntegrableOn F (openHorizontalStrip a b) ↔ IntegrableOn F (openHorizontalStrip a' b') := by
  have hmp := measurePreserving_add_right (volume : Measure ℂ) (Real.pi * Complex.I)
  have h1 : (fun w => w + (Real.pi * Complex.I)) ⁻¹' openHorizontalStrip a' b' = openHorizontalStrip a b := by
    ext w; simp [openHorizontalStrip, ha, hb]
  have h2 : (F ∘ fun w => w + (Real.pi * Complex.I)) = F := funext hF
  have key : IntegrableOn (F ∘ fun w => w + (Real.pi * Complex.I))
      ((fun w => w + (Real.pi * Complex.I)) ⁻¹' openHorizontalStrip a' b') ↔ IntegrableOn F (openHorizontalStrip a' b') :=
    hmp.integrableOn_comp_preimage (measurableEmbedding_addRight _)
  rw [h1, h2] at key
  exact key

lemma integrableOn_strip_two_pi_iff_three_pi {F : ℂ → ℝ} (hF : ∀ w, F (w + (Real.pi * Complex.I)) = F w) :
    IntegrableOn F (openHorizontalStrip (-Real.pi) Real.pi) ↔ IntegrableOn F (openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2)) := by
  have hπ := Real.pi_pos
  have e1 := integrableOn_strip_iff_and_of_le (F := F) (a := -Real.pi) (b := -(Real.pi / 2)) (c := Real.pi) (by linarith) (by linarith)
  have e2 := integrableOn_strip_iff_and_of_le (F := F) (a := -(Real.pi / 2)) (b := 0) (c := Real.pi) (by linarith) (by linarith)
  have e3 := integrableOn_strip_iff_and_of_le (F := F) (a := 0) (b := Real.pi / 2) (c := Real.pi) (by linarith) (by linarith)
  have e4 := integrableOn_strip_iff_and_of_le (F := F) (a := -(3 * Real.pi / 2)) (b := -Real.pi) (c := 3 * Real.pi / 2)
    (by linarith) (by linarith)
  have e5 := integrableOn_strip_iff_and_of_le (F := F) (a := -Real.pi) (b := Real.pi) (c := 3 * Real.pi / 2) (by linarith) (by linarith)
  have s1 := integrableOn_strip_iff_shift_pi_of_periodic hF (a := -Real.pi) (b := -(Real.pi / 2)) (a' := 0) (b' := Real.pi / 2) (by ring) (by ring)
  have s2 := integrableOn_strip_iff_shift_pi_of_periodic hF (a := -(Real.pi / 2)) (b := 0) (a' := Real.pi / 2) (b' := Real.pi) (by ring) (by ring)
  have s3 := integrableOn_strip_iff_shift_pi_of_periodic hF (a := -(3 * Real.pi / 2)) (b := -Real.pi) (a' := -(Real.pi / 2)) (b' := 0)
    (by ring) (by ring)
  have s4 := integrableOn_strip_iff_shift_pi_of_periodic hF (a := 0) (b := Real.pi / 2) (a' := Real.pi) (b' := 3 * Real.pi / 2) (by ring) (by ring)
  rw [e4, e5, e1, e2, e3, s3, s1, s2, ← s4]
  exact ⟨fun ⟨p, q, _⟩ => ⟨q, ⟨p, q, p, q⟩, p⟩, fun ⟨q, ⟨p, _⟩, _⟩ => ⟨p, q, p, q⟩⟩

def mulRealCLM (c : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ

lemma det_mulRealCLM (c : ℂ) : (mulRealCLM c).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [mulRealCLM, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Complex.sq_norm, Complex.normSq_apply]

lemma exp_image_openHorizontalStrip : Complex.exp '' openHorizontalStrip (-Real.pi) Real.pi = Complex.slitPlane := by
  ext z; constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero w⟩
    rw [← Complex.log_im, Complex.log_exp h1 h2.le]
    exact h2.ne
  · intro hz; rw [Complex.mem_slitPlane_iff_arg] at hz
    refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log hz.2⟩
    · rw [Complex.log_im]; exact Complex.neg_pi_lt_arg z
    · rw [Complex.log_im]; exact lt_of_le_of_ne (Complex.arg_le_pi z) hz.1

lemma injOn_exp_openHorizontalStrip : InjOn Complex.exp (openHorizontalStrip (-Real.pi) Real.pi) := fun _ hx _ hy h =>
  Complex.exp_inj_of_neg_pi_lt_of_le_pi hx.1 hx.2.le hy.1 hy.2.le h

lemma integrableOn_slitPlane_iff_compl_zero {f : ℂ → ℝ} : IntegrableOn f Complex.slitPlane ↔ IntegrableOn f ({0}ᶜ : Set ℂ) := by
  refine integrableOn_iff_of_subset_union_horizontalLine (b := 0) (fun z hz => Complex.slitPlane_ne_zero hz) ?_
  intro z _
  by_cases h : z ∈ Complex.slitPlane
  · exact Or.inl h
  · right; rw [Complex.mem_slitPlane_iff] at h; push Not at h; exact h.2

lemma integrableOn_slitPlane_iff_integrable {f : ℂ → ℝ} : IntegrableOn f Complex.slitPlane ↔ Integrable f := by
  rw [← integrableOn_univ]
  refine integrableOn_iff_of_subset_union_horizontalLine (b := 0) (subset_univ _) ?_
  intro z _
  by_cases h : z ∈ Complex.slitPlane
  · exact Or.inl h
  · right; rw [Complex.mem_slitPlane_iff] at h; push Not at h; exact h.2

end ExponentialStripIntegrability
end MonopoleEquations
