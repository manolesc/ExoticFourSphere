import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.PathCodRestrict
import Mathlib.GroupTheory.PushoutI

noncomputable section

open CategoryTheory

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

universe u v
variable {X : Type u} [TopologicalSpace X]

def inclusion {A B : Set X} (h : A ⊆ B) : C(A, B) := ⟨Set.inclusion h, continuous_inclusion h⟩

@[simp] lemma inclusion_apply {A B : Set X} (h : A ⊆ B) (x : A) :
    inclusion h x = ⟨x, h x.2⟩ := rfl

lemma subtypeVal_comp_inclusion {A B : Set X} (h : A ⊆ B) :
    (subtypeVal B).comp (inclusion h) = subtypeVal A := rfl

def fundamentalGroupInclusion {A B : Set X} (h : A ⊆ B) (x₀ : X) (hx : x₀ ∈ A) :
    FundamentalGroup A ⟨x₀, hx⟩ →* FundamentalGroup B ⟨x₀, h hx⟩ :=
  FundamentalGroup.map (inclusion h) ⟨x₀, hx⟩

def fundamentalGroupSubtypeVal (A : Set X) (x₀ : X) (hx : x₀ ∈ A) :
    FundamentalGroup A ⟨x₀, hx⟩ →* FundamentalGroup X x₀ :=
  FundamentalGroup.map (subtypeVal A) ⟨x₀, hx⟩

lemma FundamentalGroup.map_comp_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) (p : FundamentalGroup X x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) = FundamentalGroup.map (g.comp f) x p := by
  induction p using Quotient.inductionOn with
  | h γ => rfl

lemma fundamentalGroupSubtypeVal_comp_fundamentalGroupInclusion {A B : Set X} (h : A ⊆ B) (x₀ : X) (hx : x₀ ∈ A) :
    (fundamentalGroupSubtypeVal B x₀ (h hx)).comp (fundamentalGroupInclusion h x₀ hx) = fundamentalGroupSubtypeVal A x₀ hx := by
  ext p
  exact FundamentalGroup.map_comp_apply (inclusion h) (subtypeVal B) ⟨x₀, hx⟩ p

variable {ι : Type*}

def intersectionToMemberHom (W : ι → Set X) (C : Set X) (hCW : ∀ i, C ⊆ W i) (x₀ : X) (hx₀ : x₀ ∈ C)
    (i : ι) : FundamentalGroup C ⟨x₀, hx₀⟩ →* FundamentalGroup (W i) ⟨x₀, hCW i hx₀⟩ :=
  fundamentalGroupInclusion (hCW i) x₀ hx₀

def pushoutToFundamentalGroup (W : ι → Set X) (C : Set X) (hCW : ∀ i, C ⊆ W i) (x₀ : X)
    (hx₀ : x₀ ∈ C) :
    Monoid.PushoutI (intersectionToMemberHom W C hCW x₀ hx₀) →* FundamentalGroup X x₀ :=
  Monoid.PushoutI.lift (fun i => fundamentalGroupSubtypeVal (W i) x₀ (hCW i hx₀)) (fundamentalGroupSubtypeVal C x₀ hx₀)
    (fun i => fundamentalGroupSubtypeVal_comp_fundamentalGroupInclusion (hCW i) x₀ hx₀)

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
