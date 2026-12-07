import FourManifoldQuotient.CellHolonomy.ConjFractionalLinear

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem circle_exp_add_pi (x : ℝ) : Circle.exp (x + Real.pi) = -Circle.exp x := by
  rw [Circle.exp_add, circle_exp_pi]; simp

noncomputable def tubePath (ε : ℝ) (w : C(I, ℂ)) (θ : C(I, ℝ)) : C(I, ℂ × Circle × ℝ) :=
  ⟨fun t => (w t, Circle.exp (θ t), ε), by fun_prop⟩

@[simp] theorem tubePath_apply (ε : ℝ) (w : C(I, ℂ)) (θ : C(I, ℝ)) (t : I) :
    tubePath ε w θ t = (w t, Circle.exp (θ t), ε) := rfl

noncomputable def pantsTubePath (γ : C(I, ℂ × Circle × ℝ)) (h : ∀ t, γ t ∈ pantsTube verticalTubeRadius) :
    Path (⟨γ 0, h 0⟩ : ↥(pantsTube verticalTubeRadius)) ⟨γ 1, h 1⟩ where
  toFun t := ⟨γ t, h t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := rfl
  target' := rfl

@[simp] theorem pantsTubePath_apply_coe (γ : C(I, ℂ × Circle × ℝ)) (h : ∀ t, γ t ∈ pantsTube verticalTubeRadius) (t : I) :
    (pantsTubePath γ h t).1 = γ t := rfl

noncomputable def realSegment (a b : ℝ) : C(I, ℝ) := ⟨fun t => a + (t : ℝ) * (b - a), by fun_prop⟩

@[simp] theorem realSegment_zero (a b : ℝ) : realSegment a b 0 = a := by simp [realSegment]
@[simp] theorem realSegment_one (a b : ℝ) : realSegment a b 1 = b := by simp [realSegment]
theorem realSegment_add_pi (a b : ℝ) (t : I) :
    realSegment (a + Real.pi) (b + Real.pi) t = realSegment a b t + Real.pi := by simp [realSegment]; ring

theorem angleTurns_realSegment (a b : ℝ) :
    angleTurns (realSegment a b) = ⌊b / (2 * Real.pi)⌋ - ⌊a / (2 * Real.pi)⌋ := by simp [angleTurns]

noncomputable def complexSegment (a b : ℂ) : C(I, ℂ) := ⟨fun t => a + ((t : ℝ) : ℂ) * (b - a), by fun_prop⟩

@[simp] theorem complexSegment_zero (a b : ℂ) : complexSegment a b 0 = a := by simp [complexSegment]
@[simp] theorem complexSegment_one (a b : ℂ) : complexSegment a b 1 = b := by simp [complexSegment]
theorem complexSegment_re (a b : ℂ) (t : I) : (complexSegment a b t).re = a.re + t * (b.re - a.re) := by simp [complexSegment]
theorem complexSegment_im (a b : ℂ) (t : I) : (complexSegment a b t).im = a.im + t * (b.im - a.im) := by simp [complexSegment]

noncomputable def conjFractionalLinearPath (w : C(I, ℂ)) (hw : ∀ t, w t ≠ -1) : C(I, ℂ) :=
  ⟨fun t => conjFractionalLinear (w t), by
    unfold conjFractionalLinear
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => one_add_conj_ne_zero _ (hw t))⟩

@[simp] theorem conjFractionalLinearPath_apply (w : C(I, ℂ)) (hw : ∀ t, w t ≠ -1) (t : I) : conjFractionalLinearPath w hw t = conjFractionalLinear (w t) := rfl

variable {G : Type} [Group G]

def FoldPair (ε c : ℝ) (x y : ℂ × Circle × ℝ) : Prop :=
  x.2.2 = ε ∧ y = (conjFractionalLinear x.1, -x.2.1, ε) ∧ (x.1 ∈ midFaceBaseRegion ∨ (‖x.1 + 1‖ = 2 ∧ x.1.re ≤ c))

def FoldJumpRule (K : Holonomy ↥(pantsTube verticalTubeRadius) G) (ε c : ℝ) (h : ℂ × Circle × ℝ → G) : Prop :=
  ∀ ⦃x y x' y' : ↥(pantsTube verticalTubeRadius)⦄ (δ : Path x y) (δ' : Path x' y'),
    (∀ t, FoldPair ε c (δ t).1 (δ' t).1) →
    K.toFun δ' = (h x.1 * (h x'.1)⁻¹)⁻¹ * K.toFun δ * (h y.1 * (h y'.1)⁻¹)

noncomputable def foldJump (ε : ℝ) (h : ℂ × Circle × ℝ → G) (w : ℂ) (a : ℝ) : G :=
  h (tubePoint ε w a) * (h (tubePoint ε (conjFractionalLinear w) (a + Real.pi)))⁻¹

def IsFoldBase (c : ℝ) (w : ℂ) : Prop := w ∈ midFaceBaseRegion ∨ (‖w + 1‖ = 2 ∧ w.re ≤ c)

theorem mem_midFaceBaseRegion_or_of_isFoldBase {c : ℝ} (hc : c < 1) {w : ℂ} (h : IsFoldBase c w) :
    w ∈ midFaceBaseRegion ∨ (‖w + 1‖ = 2 ∧ w ≠ 1) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by rintro rfl; norm_num at h2; linarith⟩

theorem ne_neg_one_of_isFoldBase {c : ℝ} {w : ℂ} (h : IsFoldBase c w) : w ≠ -1 := by
  rcases h with h | ⟨h1, -⟩
  · exact ne_neg_one_of_mem_midFaceBaseRegion h
  · exact ne_neg_one_of_norm_add_one_eq_two h1

theorem exists_holonomy_fold_eq_foldJump_conj {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {ε c : ℝ} {h : ℂ × Circle × ℝ → G} (hJ : FoldJumpRule K ε c h)
    (hε0 : 0 < ε) (hε : ε < 1 / 10) (hc : c < 1) (w : C(I, ℂ)) (a b : ℝ)
    (hw : ∀ t, IsFoldBase c (w t)) :
    ∃ (x y x' y' : ↥(pantsTube verticalTubeRadius)) (δ : Path x y) (δ' : Path x' y'),
      (∀ t, (δ t).1 = (w t, Circle.exp (realSegment a b t), ε)) ∧
      (∀ t, (δ' t).1 = (conjFractionalLinear (w t), Circle.exp (realSegment (a + Real.pi) (b + Real.pi) t), ε)) ∧
      x.1.1 = w 0 ∧ y.1.1 = w 1 ∧ x'.1.1 = conjFractionalLinear (w 0) ∧ y'.1.1 = conjFractionalLinear (w 1) ∧
      K.toFun δ' = (foldJump ε h (w 0) a)⁻¹ * K.toFun δ * foldJump ε h (w 1) b := by
  have hm1 : ∀ t, tubePath ε w (realSegment a b) t ∈ pantsTube verticalTubeRadius := fun t =>
    (mem_pantsTube_and_conjFractionalLinear_mem (mem_midFaceBaseRegion_or_of_isFoldBase hc (hw t)) _ (Circle.exp (realSegment a b t)) hε0 hε).1
  have hw' : ∀ t, w t ≠ -1 := fun t => ne_neg_one_of_isFoldBase (hw t)
  have hm2 : ∀ t, tubePath ε (conjFractionalLinearPath w hw') (realSegment (a + Real.pi) (b + Real.pi)) t ∈ pantsTube verticalTubeRadius := fun t =>
    (mem_pantsTube_and_conjFractionalLinear_mem (mem_midFaceBaseRegion_or_of_isFoldBase hc (hw t)) (Circle.exp (realSegment a b t)) _ hε0 hε).2
  refine ⟨_, _, _, _, pantsTubePath _ hm1, pantsTubePath _ hm2, fun t => rfl, fun t => rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key := hJ (pantsTubePath _ hm1) (pantsTubePath _ hm2) (fun t => ⟨rfl, by
    show (conjFractionalLinear (w t), Circle.exp (realSegment (a + Real.pi) (b + Real.pi) t), ε) =
      (conjFractionalLinear (w t), -Circle.exp (realSegment a b t), ε)
    rw [realSegment_add_pi, circle_exp_add_pi], hw t⟩)
  rw [key]
  simp only [foldJump, tubePoint, tubePath_apply, conjFractionalLinearPath_apply, realSegment_zero, realSegment_one]

end FoldJumpHolonomy
end FourManifoldQuotient
