import FourManifoldQuotient.CellHolonomy.GenericLocusCoordinateChange

open Set unitInterval Metric

namespace FourManifoldQuotient
namespace GenericLocusHolonomy

noncomputable def verticalDiscRadius (x : ℂ) : ℝ := 1 / (2 + 2 * ‖x‖)
noncomputable def halfVerticalDiscRadius (x : ℂ) : ℝ := 1 / (4 + 4 * ‖x‖)
noncomputable def polydiscFiberRadius (x0 : ℂ) : ℝ := 1 / (2 + 3 * ‖x0‖)

theorem verticalDiscRadius_pos (x : ℂ) : 0 < verticalDiscRadius x := by unfold verticalDiscRadius; positivity
theorem halfVerticalDiscRadius_pos (x : ℂ) : 0 < halfVerticalDiscRadius x := by unfold halfVerticalDiscRadius; positivity
theorem polydiscFiberRadius_pos (x : ℂ) : 0 < polydiscFiberRadius x := by unfold polydiscFiberRadius; positivity
theorem halfVerticalDiscRadius_lt_verticalDiscRadius (x : ℂ) : halfVerticalDiscRadius x < verticalDiscRadius x := by
  unfold halfVerticalDiscRadius verticalDiscRadius
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith [norm_nonneg x]

theorem norm_halfVerticalDiscRadius (x : ℂ) : ‖((halfVerticalDiscRadius x : ℝ) : ℂ)‖ = halfVerticalDiscRadius x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (halfVerticalDiscRadius_pos x).le]

theorem mem_genericLocus_of_ne_zero_of_norm_lt {x s : ℂ} (hx : x ≠ 0) (hs : ‖s‖ < verticalDiscRadius x) : (x, s) ∈ genericLocus := by
  have h2 : (0 : ℝ) < 2 + 2 * ‖x‖ := by positivity
  have hs' : ‖s‖ * (2 + 2 * ‖x‖) < 1 := by
    unfold verticalDiscRadius at hs; rwa [lt_div_iff₀ h2] at hs
  have hx0 := norm_nonneg x
  have hs0 := norm_nonneg s
  refine ⟨hx, ?_, ?_, ?_⟩
  · rintro rfl; simp at hs'; nlinarith
  · intro h
    have := congrArg norm h
    simp only [norm_mul, norm_one] at this
    nlinarith
  · intro h
    have := congrArg norm h
    simp only [norm_mul, norm_one] at this
    have h1 : ‖1 + x‖ ≤ 1 + ‖x‖ := by simpa using norm_add_le (1 : ℂ) x
    nlinarith [mul_le_mul_of_nonneg_right h1 hs0]

def verticalDisc (x : ℂ) : Set ComplexTwoSpace := LinearMap.fst ℝ ℂ ℂ ⁻¹' {x} ∩ LinearMap.snd ℝ ℂ ℂ ⁻¹' ball 0 (verticalDiscRadius x)

theorem mem_verticalDisc {x : ℂ} {q : ComplexTwoSpace} : q ∈ verticalDisc x ↔ q.1 = x ∧ ‖q.2‖ < verticalDiscRadius x := by
  simp [verticalDisc]

theorem convex_verticalDisc (x : ℂ) : Convex ℝ (verticalDisc x) :=
  ((convex_singleton x).linear_preimage _).inter ((convex_ball 0 _).linear_preimage _)

theorem verticalDisc_subset_genericLocus {x : ℂ} (hx : x ≠ 0) : verticalDisc x ⊆ genericLocus := fun q hq => by
  obtain ⟨h1, h2⟩ := mem_verticalDisc.1 hq
  have : q = (x, q.2) := Prod.ext h1 rfl
  rw [this]; exact mem_genericLocus_of_ne_zero_of_norm_lt hx h2

def polydisc (x0 : ℂ) : Set ComplexTwoSpace :=
  LinearMap.fst ℝ ℂ ℂ ⁻¹' ball x0 (‖x0‖ / 4) ∩ LinearMap.snd ℝ ℂ ℂ ⁻¹' ball 0 (polydiscFiberRadius x0)

theorem mem_polydisc {x0 : ℂ} {q : ComplexTwoSpace} : q ∈ polydisc x0 ↔ ‖q.1 - x0‖ < ‖x0‖ / 4 ∧ ‖q.2‖ < polydiscFiberRadius x0 := by
  simp [polydisc, dist_eq_norm]

theorem convex_polydisc (x0 : ℂ) : Convex ℝ (polydisc x0) :=
  ((convex_ball _ _).linear_preimage _).inter ((convex_ball 0 _).linear_preimage _)

theorem isOpen_polydisc (x0 : ℂ) : IsOpen (polydisc x0) :=
  (isOpen_ball.preimage (LinearMap.fst ℝ ℂ ℂ).continuous_of_finiteDimensional).inter
    (isOpen_ball.preimage (LinearMap.snd ℝ ℂ ℂ).continuous_of_finiteDimensional)

theorem fst_ne_zero_and_norm_snd_lt_of_mem_polydisc {x0 : ℂ} {q : ComplexTwoSpace} (hq : q ∈ polydisc x0) :
    q.1 ≠ 0 ∧ ‖q.2‖ < verticalDiscRadius q.1 ∧ halfVerticalDiscRadius q.1 < polydiscFiberRadius x0 := by
  obtain ⟨h1, h2⟩ := mem_polydisc.1 hq
  have t1 : ‖x0‖ ≤ ‖q.1‖ + ‖q.1 - x0‖ := by
    have := norm_sub_le q.1 (q.1 - x0); simpa using this
  have t2 : ‖q.1‖ ≤ ‖x0‖ + ‖q.1 - x0‖ := by
    have := norm_add_le x0 (q.1 - x0); simpa using this
  have hx0 : 0 < ‖x0‖ := by linarith [norm_nonneg (q.1 - x0)]
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h, zero_sub, norm_neg] at h1; linarith
  · refine h2.trans_le ?_
    unfold polydiscFiberRadius verticalDiscRadius
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · unfold polydiscFiberRadius halfVerticalDiscRadius
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith

theorem polydisc_subset_genericLocus (x0 : ℂ) : polydisc x0 ⊆ genericLocus := fun q hq => by
  obtain ⟨h1, h2, -⟩ := fst_ne_zero_and_norm_snd_lt_of_mem_polydisc hq
  have : q = (q.1, q.2) := rfl
  rw [this]; exact mem_genericLocus_of_ne_zero_of_norm_lt h1 h2

noncomputable def affineSegment (p q : ComplexTwoSpace) (t : I) : ComplexTwoSpace := p + (t : ℝ) • (q - p)

theorem affineSegment_mem {S : Set ComplexTwoSpace} (hS : Convex ℝ S) {p q : ComplexTwoSpace} (hp : p ∈ S) (hq : q ∈ S) (t : I) :
    affineSegment p q t ∈ S :=
  hS.add_smul_sub_mem hp hq ⟨t.2.1, t.2.2⟩

theorem affineSegment_snd (p q : ComplexTwoSpace) (t : I) : (affineSegment p q t).2 = p.2 + ((t : ℝ) : ℂ) * (q.2 - p.2) := by
  simp [affineSegment, Complex.real_smul]

theorem continuous_affineSegment (p q : ComplexTwoSpace) : Continuous (affineSegment p q) := by
  unfold affineSegment; fun_prop

noncomputable def segmentPath (p q : ↥genericLocus) (h : ∀ t, affineSegment p.1 q.1 t ∈ genericLocus) : Path p q where
  toFun t := ⟨affineSegment p.1 q.1 t, h t⟩
  continuous_toFun := (continuous_affineSegment _ _).subtype_mk _
  source' := by ext : 1; simp [affineSegment]
  target' := by ext : 1; simp [affineSegment]

@[simp] theorem segmentPath_apply (p q : ↥genericLocus) (h : ∀ t, affineSegment p.1 q.1 t ∈ genericLocus) (t : I) :
    (segmentPath p q h t).1 = affineSegment p.1 q.1 t := rfl

theorem re_and_im_eq_zero_of_add_mul_sub_eq_zero {u w : ℂ} {t : ℝ} (h : u + (t : ℂ) * (w - u) = 0) :
    u.re + t * (w.re - u.re) = 0 ∧ u.im + t * (w.im - u.im) = 0 := by
  constructor
  · have := congrArg Complex.re h; simpa using this
  · have := congrArg Complex.im h; simpa using this

theorem segment_pos_to_slitPlane_ne_zero {τ : ℝ} (hτ : 0 < τ) {l : ℂ} (hl : l ∈ Complex.slitPlane) (t : I) :
    (τ : ℂ) + ((t : ℝ) : ℂ) * (l - τ) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := re_and_im_eq_zero_of_add_mul_sub_eq_zero h
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  have t0 := t.2.1; have t1 := t.2.2
  rw [Complex.mem_slitPlane_iff] at hl
  rcases hl with hl | hl
  · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · nlinarith [mul_nonneg t0 hl.le, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t) hτ.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1 / 2) hl.le,
        mul_nonneg (sub_nonneg.2 t1) hτ.le]
  · have : (t : ℝ) * l.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · rw [h3] at h1; linarith
    · exact hl h3

theorem segment_pos_to_I_mul_ne_zero {τ : ℝ} (hτ : 0 < τ) (t : I) :
    (τ : ℂ) + ((t : ℝ) : ℂ) * (Complex.I * τ - τ) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := re_and_im_eq_zero_of_add_mul_sub_eq_zero h
  simp at h1 h2
  rcases h2 with h2 | h2
  · subst h2; simp at h1; linarith
  · linarith

theorem segment_I_mul_to_neg_real_ne_zero {τ : ℝ} (hτ : 0 < τ) {l : ℂ} (hl : l.re < 0 ∧ l.im = 0) (t : I) :
    Complex.I * τ + ((t : ℝ) : ℂ) * (l - Complex.I * τ) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := re_and_im_eq_zero_of_add_mul_sub_eq_zero h
  simp [hl.2] at h1 h2
  rcases h1 with h1 | h1
  · subst h1; simp at h2; linarith
  · linarith [hl.1]

theorem segment_pos_to_pos_ne_zero {τ τ' : ℝ} (hτ : 0 < τ) (hσ : 0 < τ') (t : I) :
    (τ : ℂ) + ((t : ℝ) : ℂ) * (τ' - τ) ≠ 0 := by
  intro h
  obtain ⟨h1, -⟩ := re_and_im_eq_zero_of_add_mul_sub_eq_zero h
  simp only [Complex.ofReal_re] at h1
  have t0 := t.2.1; have t1 := t.2.2
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · nlinarith [mul_nonneg t0 hσ.le, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t) hτ.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1 / 2) hσ.le,
      mul_nonneg (sub_nonneg.2 t1) hτ.le]

variable {G : Type} [Group G]

theorem holonomy_eq_of_mem_convex (H : Holonomy ↥genericLocus G) {S : Set ComplexTwoSpace} (hS : Convex ℝ S) (hSsub : S ⊆ genericLocus) {a b : ↥genericLocus}
    (γ δ : Path a b) (hγ : ∀ t, (γ t).1 ∈ S) (hδ : ∀ t, (δ t).1 ∈ S) : H.toFun γ = H.toFun δ := by
  let f : C(S, ↥genericLocus) := ⟨fun s => ⟨s.1, hSsub s.2⟩, continuous_subtype_val.subtype_mk _⟩
  let α : C(I, S) := ⟨fun t => ⟨(γ t).1, hγ t⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let β : C(I, S) := ⟨fun t => ⟨(δ t).1, hδ t⟩,
    (continuous_subtype_val.comp δ.continuous).subtype_mk _⟩
  exact H.toFun_eq_of_factor_convex hS f α β (Subtype.ext (by simp [α, β]))
    (Subtype.ext (by simp [α, β])) γ δ (fun t => rfl) (fun t => rfl)

theorem trans_apply_mem_of_forall_mem {S : Set ComplexTwoSpace} {a b c : ↥genericLocus} (γ : Path a b) (δ : Path b c)
    (hγ : ∀ t, (γ t).1 ∈ S) (hδ : ∀ t, (δ t).1 ∈ S) (t : I) : ((γ.trans δ) t).1 ∈ S := by
  have := Path.trans_range γ δ ▸ mem_range_self (f := γ.trans δ) t
  rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact hγ u
  · rw [← hu]; exact hδ u

end GenericLocusHolonomy
end FourManifoldQuotient
