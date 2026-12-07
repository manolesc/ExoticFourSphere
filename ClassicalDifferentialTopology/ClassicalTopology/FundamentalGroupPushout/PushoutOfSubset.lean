import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.OpenCoverPushoutEquiv
import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.HomeomorphPushoutCongr

noncomputable section

open Set

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

lemma fundamentalGroupInclusion_comp_fundamentalGroupInclusion {A B Y : Set X} (hAB : A ⊆ B) (hBY : B ⊆ Y) (x₀ : X) (hx : x₀ ∈ A) :
    (fundamentalGroupInclusion hBY x₀ (hAB hx)).comp (fundamentalGroupInclusion hAB x₀ hx) = fundamentalGroupInclusion (hAB.trans hBY) x₀ hx := by
  ext p
  exact FundamentalGroup.map_comp_apply (inclusion hAB) (inclusion hBY) ⟨x₀, hx⟩ p

def pushoutToFundamentalGroupOfSubset (W : ι → Set X) (C : Set X) (hCW : ∀ i, C ⊆ W i) (x₀ : X)
    (hx₀ : x₀ ∈ C) (Y : Set X) (hWY : ∀ i, W i ⊆ Y) (hCY : C ⊆ Y) :
    Monoid.PushoutI (intersectionToMemberHom W C hCW x₀ hx₀) →* FundamentalGroup Y ⟨x₀, hCY hx₀⟩ :=
  Monoid.PushoutI.lift (fun i => fundamentalGroupInclusion (hWY i) x₀ (hCW i hx₀)) (fundamentalGroupInclusion hCY x₀ hx₀)
    (fun i => fundamentalGroupInclusion_comp_fundamentalGroupInclusion (hCW i) (hWY i) x₀ hx₀)

@[simp] lemma pushoutToFundamentalGroupOfSubset_of (W : ι → Set X) (C : Set X) (hCW : ∀ i, C ⊆ W i)
    (x₀ : X) (hx₀ : x₀ ∈ C) (Y : Set X) (hWY : ∀ i, W i ⊆ Y) (hCY : C ⊆ Y) (i : ι) (g) :
    pushoutToFundamentalGroupOfSubset W C hCW x₀ hx₀ Y hWY hCY (Monoid.PushoutI.of i g) =
      fundamentalGroupInclusion (hWY i) x₀ (hCW i hx₀) g :=
  Monoid.PushoutI.lift_of _ _ _ _

@[simp] lemma pushoutToFundamentalGroupOfSubset_base (W : ι → Set X) (C : Set X) (hCW : ∀ i, C ⊆ W i)
    (x₀ : X) (hx₀ : x₀ ∈ C) (Y : Set X) (hWY : ∀ i, W i ⊆ Y) (hCY : C ⊆ Y) (g) :
    pushoutToFundamentalGroupOfSubset W C hCW x₀ hx₀ Y hWY hCY (Monoid.PushoutI.base _ g) =
      fundamentalGroupInclusion hCY x₀ hx₀ g :=
  Monoid.PushoutI.lift_base _ _ _ _

def preimageValHomeomorph {S Y : Set X} (hSY : S ⊆ Y) :
    ↥(Subtype.val ⁻¹' S : Set Y) ≃ₜ ↥S where
  toFun y := ⟨y.1.1, y.2⟩
  invFun s := ⟨⟨s.1, hSY s.2⟩, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
