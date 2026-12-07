import FourManifoldQuotient.CellHolonomy.PantsAngleLift

open Set unitInterval Classical Real

namespace FourManifoldQuotient
namespace PantsHolonomy

abbrev LiftedTubeCoords := ℂ × ℝ × ℝ

def liftedTubeDomain : Set LiftedTubeCoords := {z | z.1 ≠ 1 ∧ z.1 ≠ -1 ∧ 0 < z.2.2 ∧ z.2.2 < 1}

section
variable {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
  (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w)

noncomputable def liftedCovering {A : Set LiftedTubeCoords} (hA : A ⊆ liftedTubeDomain) : C(A, ↥(pantsTube ρ)) where
  toFun z := ⟨(z.1.1, Circle.exp z.1.2.1, z.1.2.2 * ρ z.1.1), (hA z.2).1, (hA z.2).2.1,
    mul_pos (hA z.2).2.2.1 (hρp _ (hA z.2).1 (hA z.2).2.1),
    mul_lt_of_lt_one_left (hρp _ (hA z.2).1 (hA z.2).2.1) (hA z.2).2.2.2⟩
  continuous_toFun := by
    have h1 : Continuous fun z : A => ρ z.1.1 :=
      hρc.comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun z => ⟨(hA z.2).1, (hA z.2).2.1⟩
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((Circle.exp.continuous.comp ((continuous_fst.comp continuous_snd).comp
        continuous_subtype_val)).prodMk
        (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).mul h1))

@[simp] theorem coe_liftedCovering_apply {A : Set LiftedTubeCoords} (hA : A ⊆ liftedTubeDomain) (z : A) :
    ((liftedCovering hρc hρp hA z : ↥(pantsTube ρ)) : ℂ × Circle × ℝ) =
      (z.1.1, Circle.exp z.1.2.1, z.1.2.2 * ρ z.1.1) := rfl

noncomputable def liftPoint (p : ↥(pantsTube ρ)) (θ : ℝ) : LiftedTubeCoords := (p.1.1, θ, p.1.2.2 / ρ p.1.1)

include hρp in
theorem liftPoint_mem_liftedTubeDomain (p : ↥(pantsTube ρ)) (θ : ℝ) : liftPoint p θ ∈ liftedTubeDomain := by
  obtain ⟨h1, h2, h3, h4⟩ := p.2
  have hp := hρp _ h1 h2
  exact ⟨h1, h2, div_pos h3 hp, (div_lt_one hp).2 h4⟩

theorem liftedCovering_liftPoint {A : Set LiftedTubeCoords} (hA : A ⊆ liftedTubeDomain) (p : ↥(pantsTube ρ)) (θ : ℝ) (h : liftPoint p θ ∈ A)
    (hθ : Circle.exp θ = p.1.2.1) : liftedCovering hρc hρp hA ⟨liftPoint p θ, h⟩ = p := by
  obtain ⟨h1, h2, -, -⟩ := p.2
  apply Subtype.ext
  simp only [coe_liftedCovering_apply, liftPoint]
  rw [hθ, div_mul_cancel₀ _ (hρp _ h1 h2).ne']

noncomputable def liftPath (γ : C(I, ↥(pantsTube ρ))) (θ : C(I, ℝ)) : C(I, LiftedTubeCoords) where
  toFun t := liftPoint (γ t) (θ t)
  continuous_toFun := by
    have h0 : Continuous fun t => (γ t).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
    have h1 : Continuous fun t => ρ (γ t).1.1 :=
      hρc.comp_continuous h0 fun t => ⟨(γ t).2.1, (γ t).2.2.1⟩
    have h2 : Continuous fun t => (γ t).1.2.2 :=
      (continuous_snd.comp continuous_snd).comp (continuous_subtype_val.comp γ.continuous)
    exact h0.prodMk (θ.continuous.prodMk (h2.div h1 fun t => (hρp _ (γ t).2.1 (γ t).2.2.1).ne'))

@[simp] theorem liftPath_apply (γ : C(I, ↥(pantsTube ρ))) (θ : C(I, ℝ)) (t : I) :
    liftPath hρc hρp γ θ t = liftPoint (γ t) (θ t) := rfl

end

def closedHalfPlanePunctured (sg : ℝ) : Set ℂ := {w | 0 ≤ sg * w.im ∧ w ≠ 1 ∧ w ≠ -1}
def liftedHalfPlane (sg : ℝ) : Set LiftedTubeCoords := closedHalfPlanePunctured sg ×ˢ (univ ×ˢ Ioo (0 : ℝ) 1)
noncomputable def halfPlaneCenter (sg : ℝ) : LiftedTubeCoords := ((sg : ℂ) * Complex.I, 0, 1 / 2)

theorem starConvex_closedHalfPlanePunctured {sg : ℝ} (hsg : sg * sg = 1) : StarConvex ℝ ((sg : ℂ) * Complex.I) (closedHalfPlanePunctured sg) := by
  intro y hy a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hy
  have him : (a • ((sg : ℂ) * Complex.I) + b • y).im = a * sg + b * y.im := by simp
  have key : ∀ u : ℂ, u.im = 0 → a • ((sg : ℂ) * Complex.I) + b • y = u → a = 0 := by
    intro u hu h
    have := congrArg Complex.im h
    rw [him, hu] at this
    have e : a * (sg * sg) + b * (sg * y.im) = sg * (a * sg + b * y.im) := by ring
    rw [this, hsg, mul_zero] at e
    nlinarith [mul_nonneg hb h1]
  have hb1 : ∀ u : ℂ, u.im = 0 → a • ((sg : ℂ) * Complex.I) + b • y = u → y = u := by
    intro u hu h
    have ha0 := key u hu h
    have : b = 1 := by linarith
    subst ha0 this
    simpa using h
  refine ⟨?_, fun h => h2 (hb1 1 (by simp) h), fun h => h3 (hb1 (-1) (by simp) h)⟩
  rw [him]
  have e : sg * (a * sg + b * y.im) = a * (sg * sg) + b * (sg * y.im) := by ring
  rw [e, hsg]
  nlinarith [mul_nonneg hb h1]

theorem starConvex_liftedHalfPlane {sg : ℝ} (hsg : sg * sg = 1) : StarConvex ℝ (halfPlaneCenter sg) (liftedHalfPlane sg) :=
  (starConvex_closedHalfPlanePunctured hsg).prod ((starConvex_univ _).prod ((convex_Ioo (0 : ℝ) 1).starConvex (by norm_num)))

theorem halfPlaneCenter_mem_liftedHalfPlane {sg : ℝ} (hsg : sg * sg = 1) : halfPlaneCenter sg ∈ liftedHalfPlane sg := by
  simp only [liftedHalfPlane, halfPlaneCenter, closedHalfPlanePunctured, mem_prod, mem_setOf_eq, mem_univ, mem_Ioo, true_and]
  refine ⟨⟨by simp [hsg], ?_, ?_⟩, by norm_num, by norm_num⟩ <;> intro h <;>
    have := congrArg Complex.re h <;> simp at this

theorem liftedHalfPlane_subset_liftedTubeDomain (sg : ℝ) : liftedHalfPlane sg ⊆ liftedTubeDomain := fun z hz => ⟨hz.1.2.1, hz.1.2.2, hz.2.2.1, hz.2.2.2⟩

def verticalStrip (T : Set ℝ) : Set LiftedTubeCoords := {w : ℂ | w.re ∈ T} ×ˢ (univ ×ˢ Ioo (0 : ℝ) 1)
def liftedRealInterval (T : Set ℝ) : Set LiftedTubeCoords := {w : ℂ | w.im = 0 ∧ w.re ∈ T} ×ˢ (univ ×ˢ Ioo (0 : ℝ) 1)

theorem convex_verticalStrip {T : Set ℝ} (hT : Convex ℝ T) : Convex ℝ (verticalStrip T) :=
  (hT.linear_preimage Complex.reLm).prod (convex_univ.prod (convex_Ioo 0 1))

theorem convex_liftedRealInterval {T : Set ℝ} (hT : Convex ℝ T) : Convex ℝ (liftedRealInterval T) := by
  have h1 : Convex ℝ {w : ℂ | w.im = 0 ∧ w.re ∈ T} :=
    ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm).inter (hT.linear_preimage Complex.reLm)
  exact h1.prod (convex_univ.prod (convex_Ioo 0 1))

theorem ne_one_of_re_mem {T : Set ℝ} (h1 : (1 : ℝ) ∉ T) {w : ℂ} (hw : w.re ∈ T) : w ≠ 1 := by
  rintro rfl; exact h1 (by simpa using hw)
theorem ne_neg_one_of_re_mem {T : Set ℝ} (h1 : (-1 : ℝ) ∉ T) {w : ℂ} (hw : w.re ∈ T) : w ≠ -1 := by
  rintro rfl; exact h1 (by simpa using hw)

theorem verticalStrip_subset_liftedTubeDomain {T : Set ℝ} (h1 : (1 : ℝ) ∉ T) (h2 : (-1 : ℝ) ∉ T) : verticalStrip T ⊆ liftedTubeDomain :=
  fun z hz => ⟨ne_one_of_re_mem h1 hz.1, ne_neg_one_of_re_mem h2 hz.1, hz.2.2.1, hz.2.2.2⟩

theorem liftedRealInterval_subset_liftedHalfPlane {T : Set ℝ} (h1 : (1 : ℝ) ∉ T) (h2 : (-1 : ℝ) ∉ T) (sg : ℝ) : liftedRealInterval T ⊆ liftedHalfPlane sg :=
  fun z hz => ⟨⟨by simp [hz.1.1], ne_one_of_re_mem h1 hz.1.2, ne_neg_one_of_re_mem h2 hz.1.2⟩, hz.2⟩

noncomputable def fullTurnVector : LiftedTubeCoords := (0, 2 * π, 0)

theorem add_int_smul_fullTurnVector (z : LiftedTubeCoords) (k : ℤ) : z + (k : ℝ) • fullTurnVector = (z.1, z.2.1 + (k : ℝ) * (2 * π), z.2.2) := by
  ext <;> simp [fullTurnVector]

theorem add_int_smul_fullTurnVector_mem_liftedHalfPlane (sg : ℝ) (k : ℤ) (z : LiftedTubeCoords) (hz : z ∈ liftedHalfPlane sg) : z + (k : ℝ) • fullTurnVector ∈ liftedHalfPlane sg := by
  rw [add_int_smul_fullTurnVector]; exact ⟨hz.1, trivial, hz.2.2⟩

theorem add_int_smul_fullTurnVector_mem_liftedRealInterval (T : Set ℝ) (k : ℤ) (z : LiftedTubeCoords) (hz : z ∈ liftedRealInterval T) : z + (k : ℝ) • fullTurnVector ∈ liftedRealInterval T := by
  rw [add_int_smul_fullTurnVector]; exact ⟨hz.1, trivial, hz.2.2⟩

theorem liftedCovering_add_int_smul_fullTurnVector {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
    (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) {A : Set LiftedTubeCoords} (hA : A ⊆ liftedTubeDomain) (k : ℤ) (z : LiftedTubeCoords)
    (hz : z ∈ A) (hz' : z + (k : ℝ) • fullTurnVector ∈ A) :
    liftedCovering hρc hρp hA ⟨z + (k : ℝ) • fullTurnVector, hz'⟩ = liftedCovering hρc hρp hA ⟨z, hz⟩ := by
  apply Subtype.ext
  simp only [coe_liftedCovering_apply, add_int_smul_fullTurnVector]
  rw [exp_add_int_mul_two_pi]

end PantsHolonomy
end FourManifoldQuotient
