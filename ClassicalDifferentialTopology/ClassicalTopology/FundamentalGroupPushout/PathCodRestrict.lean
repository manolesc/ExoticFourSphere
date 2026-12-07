import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

open unitInterval Set

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

variable {X : Type*} [TopologicalSpace X] {S : Set X}

def _root_.Path.codRestrict {a b : X} (γ : Path a b) (ha : a ∈ S) (hb : b ∈ S) (h : ∀ t, γ t ∈ S) :
    Path (⟨a, ha⟩ : S) ⟨b, hb⟩ where
  toFun t := ⟨γ t, h t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

@[simp]
lemma _root_.Path.codRestrict_apply_coe {a b : X} (γ : Path a b) (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ t, γ t ∈ S) (t : I) : ((Path.codRestrict γ ha hb h) t : X) = γ t := rfl

lemma _root_.Path.codRestrict_apply {a b : X} (γ : Path a b) (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ t, γ t ∈ S) (t : I) : (Path.codRestrict γ ha hb h) t = ⟨γ t, h t⟩ := rfl

abbrev subtypeVal (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

@[simp] lemma subtypeVal_apply (x : S) : subtypeVal S x = (x : X) := rfl

@[simp]
lemma _root_.Path.map_codRestrict {a b : X} (γ : Path a b) (ha : a ∈ S) (hb : b ∈ S) (h : ∀ t, γ t ∈ S) :
    (Path.codRestrict γ ha hb h).map continuous_subtype_val = γ := by
  ext; rfl

lemma _root_.Path.map_subtypeVal_codRestrict {a b : X} (γ : Path a b) (ha : a ∈ S) (hb : b ∈ S) (h : ∀ t, γ t ∈ S) :
    (Path.codRestrict γ ha hb h).map (subtypeVal S).continuous = γ := by
  ext; rfl

lemma _root_.Path.eq_of_map_val_eq {a b : S} {p q : Path a b}
    (hpq : p.map continuous_subtype_val = q.map continuous_subtype_val) : p = q := by
  ext t
  exact congrArg (fun r : Path (a : X) b => r t) hpq

lemma _root_.Path.codRestrict_map_val {a b : S} (p : Path a b) :
    Path.codRestrict (p.map continuous_subtype_val) a.2 b.2 (fun t => (p t).2) = p := by
  ext; rfl

lemma _root_.Path.codRestrict_trans {a b c : X} (γ : Path a b) (γ' : Path b c) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (h : ∀ t, (γ.trans γ') t ∈ S) (hγ : ∀ t, γ t ∈ S) (hγ' : ∀ t, γ' t ∈ S) :
    Path.codRestrict (γ.trans γ') ha hc h = (Path.codRestrict γ ha hb hγ).trans (Path.codRestrict γ' hb hc hγ') :=
  Path.eq_of_map_val_eq (by rw [Path.map_codRestrict, Path.map_trans, Path.map_codRestrict, Path.map_codRestrict])

@[simp]
lemma _root_.Path.codRestrict_refl (a : X) (ha : a ∈ S) :
    Path.codRestrict (Path.refl a) ha ha (fun _ => ha) = Path.refl (⟨a, ha⟩ : S) := by
  ext; rfl

lemma _root_.Path.codRestrict_congr {a b : X} {γ γ' : Path a b} (hγγ' : γ = γ') (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ t, γ t ∈ S) (h' : ∀ t, γ' t ∈ S) :
    Path.codRestrict γ ha hb h = Path.codRestrict γ' ha hb h' := by
  subst hγγ'; rfl

def _root_.Path.Homotopy.codRestrict {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁) (ha : a ∈ S)
    (hb : b ∈ S) (h₀ : ∀ t, γ₀ t ∈ S) (h₁ : ∀ t, γ₁ t ∈ S) (hF : ∀ p, F p ∈ S) :
    (Path.codRestrict γ₀ ha hb h₀).Homotopy (Path.codRestrict γ₁ ha hb h₁) where
  toFun p := ⟨F p, hF p⟩
  continuous_toFun := F.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (F.apply_zero t)
  map_one_left t := Subtype.ext (F.apply_one t)
  prop' t _ hx := Subtype.ext (F.eq_fst t hx)

@[simp]
lemma _root_.Path.Homotopy.codRestrict_apply_coe {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁)
    (ha : a ∈ S) (hb : b ∈ S) (h₀ : ∀ t, γ₀ t ∈ S) (h₁ : ∀ t, γ₁ t ∈ S) (hF : ∀ p, F p ∈ S)
    (p : I × I) : ((Path.Homotopy.codRestrict F ha hb h₀ h₁ hF) p : X) = F p := rfl

lemma _root_.Path.Homotopy.mem_left {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁)
    (hF : ∀ p, F p ∈ S) (t : I) : γ₀ t ∈ S := by simpa using hF (0, t)

lemma _root_.Path.Homotopy.mem_right {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁)
    (hF : ∀ p, F p ∈ S) (t : I) : γ₁ t ∈ S := by simpa using hF (1, t)

lemma _root_.FundamentalGroup.map_subtypeVal_fromPath_codRestrict {x₀ : X} (hx : x₀ ∈ S) (γ : Path x₀ x₀)
    (h : ∀ t, γ t ∈ S) :
    FundamentalGroup.map (subtypeVal S) ⟨x₀, hx⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.codRestrict γ hx hx h))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  change Path.Homotopic.Quotient.mk ((Path.codRestrict γ hx hx h).map (subtypeVal S).continuous) = _
  rw [Path.map_subtypeVal_codRestrict]

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
