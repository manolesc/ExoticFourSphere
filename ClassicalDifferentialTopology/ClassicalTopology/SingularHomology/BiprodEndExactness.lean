import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace BiprodEndExactness

variable {C : Type u} [Category.{v} C] [Abelian C] {A M B Z : C}

def biprodEndOfEnd (f : A ⟶ A) : A ⊞ A ⟶ A ⊞ A :=
  biprod.lift (biprod.desc (𝟙 A) f) (-biprod.desc (𝟙 A) (𝟙 A))

@[reassoc (attr := simp)]
lemma biprodEndOfEnd_fst (f : A ⟶ A) : biprodEndOfEnd f ≫ biprod.fst = biprod.desc (𝟙 A) f :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
lemma biprodEndOfEnd_snd (f : A ⟶ A) : biprodEndOfEnd f ≫ biprod.snd = -biprod.desc (𝟙 A) (𝟙 A) :=
  biprod.lift_snd _ _

lemma lift_biprodEndOfEnd (f : A ⟶ A) (a b : Z ⟶ A) :
    biprod.lift a b ≫ biprodEndOfEnd f = biprod.lift (a + b ≫ f) (-(a + b)) := by
  apply biprod.hom_ext
  · rw [Category.assoc, biprodEndOfEnd_fst, biprod.lift_desc, biprod.lift_fst, Category.comp_id]
  · rw [Category.assoc, biprodEndOfEnd_snd, Preadditive.comp_neg, biprod.lift_desc, biprod.lift_snd,
      Category.comp_id, Category.comp_id]

@[reassoc]
lemma inr_biprodEndOfEnd (f : A ⟶ A) : biprod.inr ≫ biprodEndOfEnd f = biprod.lift f (-𝟙 A) := by
  apply biprod.hom_ext <;> simp [biprodEndOfEnd]

lemma eq_lift_fst_snd (y : Z ⟶ A ⊞ A) : y = biprod.lift (y ≫ biprod.fst) (y ≫ biprod.snd) := by
  apply biprod.hom_ext <;> simp

section

variable (f : A ⟶ A) (ι : A ⟶ M) (δ : M ⟶ B ⊞ B) (g : B ⟶ B)

lemma sub_id_comp_eq_zero_of_comp_desc_eq_zero (h : biprodEndOfEnd f ≫ biprod.desc ι ι = 0) : (f - 𝟙 A) ≫ ι = 0 := by
  have := biprod.inr ≫= h
  rw [inr_biprodEndOfEnd_assoc, biprod.lift_desc, comp_zero, Preadditive.neg_comp, Category.id_comp,
    ← sub_eq_add_neg] at this
  rw [Preadditive.sub_comp, Category.id_comp, this]

lemma comp_snd_eq_zero_of_desc_comp_eq_zero (h : biprod.desc ι ι ≫ δ = 0) : ι ≫ δ ≫ biprod.snd = 0 := by
  have := biprod.inl ≫= h
  rw [biprod.inl_desc_assoc, comp_zero] at this
  rw [reassoc_of% this, zero_comp]

lemma fst_eq_neg_snd_comp_of_comp_biprodEndOfEnd_eq_zero (h : δ ≫ biprodEndOfEnd g = 0) :
    δ ≫ biprod.fst = -(δ ≫ biprod.snd ≫ g) := by
  have h1 := h =≫ biprod.fst
  rw [Category.assoc, biprodEndOfEnd_fst, zero_comp, biprod.desc_eq, Preadditive.comp_add,
    Category.comp_id] at h1
  exact eq_neg_of_add_eq_zero_left h1

lemma fst_add_snd_eq_zero_of_comp_biprodEndOfEnd_eq_zero (h : δ ≫ biprodEndOfEnd g = 0) :
    δ ≫ biprod.fst + δ ≫ biprod.snd = 0 := by
  have h2 := h =≫ biprod.snd
  rw [Category.assoc, biprodEndOfEnd_snd, zero_comp, Preadditive.comp_neg, biprod.desc_eq,
    Preadditive.comp_add, Category.comp_id, Category.comp_id, neg_eq_zero] at h2
  exact h2

lemma snd_comp_sub_id_eq_zero_of_comp_biprodEndOfEnd_eq_zero (h : δ ≫ biprodEndOfEnd g = 0) : (δ ≫ biprod.snd) ≫ (g - 𝟙 B) = 0 := by
  have h1 := fst_eq_neg_snd_comp_of_comp_biprodEndOfEnd_eq_zero δ g h
  have h2 := fst_add_snd_eq_zero_of_comp_biprodEndOfEnd_eq_zero δ g h
  rw [h1, neg_add_eq_zero] at h2
  rw [Preadditive.comp_sub, Category.comp_id, Category.assoc, ← h2, sub_self]

theorem exact_sub_id_of_exact_biprodEndOfEnd (h : biprodEndOfEnd f ≫ biprod.desc ι ι = 0)
    (H : (ShortComplex.mk (biprodEndOfEnd f) (biprod.desc ι ι) h).Exact) :
    (ShortComplex.mk (f - 𝟙 A) ι (sub_id_comp_eq_zero_of_comp_desc_eq_zero f ι h)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z x hx
  have hx' : biprod.lift (0 : Z ⟶ A) x ≫ biprod.desc ι ι = 0 := by
    rw [biprod.lift_desc, zero_comp, zero_add]; exact hx
  obtain ⟨Z', π, hπ, y, hy⟩ := H.exact_up_to_refinements (biprod.lift 0 x) hx'
  refine ⟨Z', π, hπ, y ≫ biprod.snd, ?_⟩
  dsimp only at hy ⊢
  rw [eq_lift_fst_snd y, lift_biprodEndOfEnd] at hy
  have e1 := hy =≫ biprod.fst
  have e2 := hy =≫ biprod.snd
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, comp_zero] at e1 e2
  rw [e2, Preadditive.comp_sub, Category.comp_id, ← neg_eq_of_add_eq_zero_left e1.symm]
  simp only [Category.assoc]
  abel

theorem exact_comp_snd_of_exact_desc (h : biprod.desc ι ι ≫ δ = 0)
    (H : (ShortComplex.mk (biprod.desc ι ι) δ h).Exact) (h' : δ ≫ biprodEndOfEnd g = 0) :
    (ShortComplex.mk ι (δ ≫ biprod.snd) (comp_snd_eq_zero_of_desc_comp_eq_zero ι δ h)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z x hx
  dsimp only at hx
  have hx' : x ≫ δ = 0 := by
    apply biprod.hom_ext
    · rw [Category.assoc, fst_eq_neg_snd_comp_of_comp_biprodEndOfEnd_eq_zero δ g h', Preadditive.comp_neg,
        reassoc_of% hx, zero_comp, neg_zero, zero_comp]
    · rw [Category.assoc, zero_comp]; exact hx
  obtain ⟨Z', π, hπ, y, hy⟩ := H.exact_up_to_refinements x hx'
  refine ⟨Z', π, hπ, y ≫ biprod.fst + y ≫ biprod.snd, ?_⟩
  dsimp only at hy ⊢
  rw [hy, biprod.desc_eq, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Category.assoc]

theorem exact_comp_snd_sub_id_of_exact_biprodEndOfEnd (h : δ ≫ biprodEndOfEnd g = 0)
    (H : (ShortComplex.mk δ (biprodEndOfEnd g) h).Exact) :
    (ShortComplex.mk (δ ≫ biprod.snd) (g - 𝟙 B) (snd_comp_sub_id_eq_zero_of_comp_biprodEndOfEnd_eq_zero δ g h)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z b hb
  dsimp only at hb
  have hb' : biprod.lift (-b) b ≫ biprodEndOfEnd g = 0 := by
    rw [lift_biprodEndOfEnd]
    apply biprod.hom_ext
    · rw [biprod.lift_fst, zero_comp, neg_add_eq_sub]
      rw [Preadditive.comp_sub, Category.comp_id] at hb
      exact hb
    · rw [biprod.lift_snd, zero_comp, neg_add_cancel, neg_zero]
  obtain ⟨Z', π, hπ, y, hy⟩ := H.exact_up_to_refinements (biprod.lift (-b) b) hb'
  refine ⟨Z', π, hπ, y, ?_⟩
  dsimp only at hy ⊢
  have := congrArg (· ≫ biprod.snd) hy
  simpa only [Category.assoc, biprod.lift_snd] using this

end

end BiprodEndExactness

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
