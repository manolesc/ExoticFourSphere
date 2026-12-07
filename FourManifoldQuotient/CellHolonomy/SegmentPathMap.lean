import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import FourManifoldQuotient.CellHolonomy.CodimTwoHolonomyExtensionStatement

open Set unitInterval Metric

namespace FourManifoldQuotient

namespace SegmentPath

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S)

def segmentMap (x y : S) (u : I) : S :=
  ⟨(1 - (u : ℝ)) • (x : E) + (u : ℝ) • (y : E),
    hS x.2 y.2 (sub_nonneg.mpr u.2.2) u.2.1 (by ring)⟩

include hS in
lemma coe_segmentMap (x y : S) (u : I) :
    (segmentMap hS x y u : E) = (1 - (u : ℝ)) • (x : E) + (u : ℝ) • (y : E) := rfl

lemma continuous_segmentMap {Z : Type} [TopologicalSpace Z] {f g : Z → S} {h : Z → I}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun z => segmentMap hS (f z) (g z) (h z) :=
  Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp hh)).smul
    (continuous_subtype_val.comp hf)).add
    ((continuous_subtype_val.comp hh).smul (continuous_subtype_val.comp hg))) _

@[simp] lemma segmentMap_zero (x y : S) : segmentMap hS x y 0 = x := Subtype.ext (by simp [segmentMap])
@[simp] lemma segmentMap_one (x y : S) : segmentMap hS x y 1 = y := Subtype.ext (by simp [segmentMap])
@[simp] lemma segmentMap_self (x : S) (u : I) : segmentMap hS x x u = x :=
  Subtype.ext (by simp only [segmentMap]; rw [← add_smul]; simp)

variable {W G : Type} [TopologicalSpace W] [Group G]

def verticalPath (w : W) (s t : S) : Path (w, s) (w, t) where
  toFun u := (w, segmentMap hS s t u)
  continuous_toFun := continuous_const.prodMk
    (continuous_segmentMap hS continuous_const continuous_const continuous_id)
  source' := by simp
  target' := by simp

theorem toFun_mul_toFun_verticalPath_eq_of_fst_eq (H : Holonomy (W × S) G) {p q : W × S} (γ : Path p q) {s t : S}
    (η : Path (p.1, s) (q.1, t)) (hη : ∀ x, (η x).1 = (γ x).1) :
    H.toFun γ * H.toFun (verticalPath hS q.1 q.2 t) = H.toFun (verticalPath hS p.1 p.2 s) * H.toFun η := by
  let F : C(I × I, W × S) :=
    ⟨fun z => ((γ z.1).1, segmentMap hS (γ z.1).2 (η z.1).2 z.2),
      (continuous_fst.comp (γ.continuous.comp continuous_fst)).prodMk
        (continuous_segmentMap hS (continuous_snd.comp (γ.continuous.comp continuous_fst))
          (continuous_snd.comp (η.continuous.comp continuous_fst)) continuous_snd)⟩
  refine H.toFun_mul_eq_of_square F γ (verticalPath hS q.1 q.2 t) (verticalPath hS p.1 p.2 s) η ?_ ?_ ?_ ?_
  · intro x; simp [F]
  · intro u; simp [F, verticalPath]
  · intro u; simp [F, verticalPath]
  · intro x; simp [F]; exact Prod.ext (hη x) rfl

lemma toFun_verticalPath_self (H : Holonomy (W × S) G) (w : W) (s : S) : H.toFun (verticalPath hS w s s) = 1 := by
  rw [H.toFun_eq_of_coe_eq (verticalPath hS w s s) (Path.refl (w, s)) (funext fun u => by simp [verticalPath]), H.toFun_refl]

end

end SegmentPath

end FourManifoldQuotient
