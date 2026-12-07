import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.PushoutI

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma _root_.FundamentalGroup.map_fromPath_mk (f : C(X, Y)) (x : X) (γ : Path x x) :
    FundamentalGroup.map f x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)) := rfl

def _root_.Homeomorph.fundamentalGroupMulEquiv (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map (e : C(X, Y)) x
  invFun := FundamentalGroup.mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x)
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h γ =>
      change FundamentalGroup.mapOfEq _ _
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map _))) = _
      rw [FundamentalGroup.mapOfEq_apply]
      exact congr_arg Path.Homotopic.Quotient.mk (by ext t; exact e.symm_apply_apply _)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h δ =>
      change FundamentalGroup.map _ _ (FundamentalGroup.mapOfEq _ _
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) = _
      rw [FundamentalGroup.mapOfEq_apply]
      exact congr_arg Path.Homotopic.Quotient.mk (by ext t; exact e.apply_symm_apply _)
  map_mul' := map_mul _

@[simp]
lemma _root_.Homeomorph.fundamentalGroupMulEquiv_apply (e : X ≃ₜ Y) (x : X)
    (g : FundamentalGroup X x) :
    e.fundamentalGroupMulEquiv x g = FundamentalGroup.map (e : C(X, Y)) x g := rfl

lemma _root_.Homeomorph.fundamentalGroupMulEquiv_symm_apply (e : X ≃ₜ Y) (x : X)
    (g : FundamentalGroup Y (e x)) :
    (e.fundamentalGroupMulEquiv x).symm g =
      FundamentalGroup.mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x) g := rfl

lemma _root_.Homeomorph.coe_fundamentalGroupMulEquiv_toMonoidHom (e : X ≃ₜ Y) (x : X) :
    (e.fundamentalGroupMulEquiv x).toMonoidHom = FundamentalGroup.map (e : C(X, Y)) x := rfl

end

section

open Monoid

variable {ι : Type*} {G G' : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (G' i)]
  {H H' : Type*} [Group H] [Group H'] {φ : ∀ i, H →* G i} {φ' : ∀ i, H' →* G' i}

def _root_.Monoid.PushoutI.congrHom (e : ∀ i, G i →* G' i) (eH : H →* H')
    (h : ∀ i, (e i).comp (φ i) = (φ' i).comp eH) : PushoutI φ →* PushoutI φ' :=
  PushoutI.lift (fun i => (PushoutI.of (φ := φ') i).comp (e i)) ((PushoutI.base φ').comp eH)
    (fun i => by
      rw [MonoidHom.comp_assoc, h, ← MonoidHom.comp_assoc, PushoutI.of_comp_eq_base])

@[simp]
lemma _root_.Monoid.PushoutI.congrHom_of (e : ∀ i, G i →* G' i) (eH : H →* H')
    (h : ∀ i, (e i).comp (φ i) = (φ' i).comp eH) (i : ι) (g : G i) :
    PushoutI.congrHom e eH h (PushoutI.of i g) = PushoutI.of i (e i g) := by
  simp [PushoutI.congrHom]

@[simp]
lemma _root_.Monoid.PushoutI.congrHom_base (e : ∀ i, G i →* G' i) (eH : H →* H')
    (h : ∀ i, (e i).comp (φ i) = (φ' i).comp eH) (x : H) :
    PushoutI.congrHom e eH h (PushoutI.base φ x) = PushoutI.base φ' (eH x) := by
  simp [PushoutI.congrHom]

lemma _root_.Monoid.PushoutI.symm_comp_eq_comp_symm (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) (i : ι) :
    (e i).symm.toMonoidHom.comp (φ' i) = (φ i).comp eH.symm.toMonoidHom := by
  ext x'
  have hx := DFunLike.congr_fun (h i) (eH.symm x')
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply] at hx
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, ← hx,
    MulEquiv.symm_apply_apply]

def _root_.Monoid.PushoutI.congr (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) :
    PushoutI φ ≃* PushoutI φ' :=
  MonoidHom.toMulEquiv
    (PushoutI.congrHom (fun i => (e i).toMonoidHom) eH.toMonoidHom h)
    (PushoutI.congrHom (fun i => (e i).symm.toMonoidHom) eH.symm.toMonoidHom
      (PushoutI.symm_comp_eq_comp_symm e eH h))
    (PushoutI.hom_ext (fun i => by ext; simp) (by ext; simp))
    (PushoutI.hom_ext (fun i => by ext; simp) (by ext; simp))

@[simp]
lemma _root_.Monoid.PushoutI.congr_of (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) (i : ι) (g : G i) :
    PushoutI.congr e eH h (PushoutI.of i g) = PushoutI.of i (e i g) := by
  simp [PushoutI.congr]

@[simp]
lemma _root_.Monoid.PushoutI.congr_base (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) (x : H) :
    PushoutI.congr e eH h (PushoutI.base φ x) = PushoutI.base φ' (eH x) := by
  simp [PushoutI.congr]

@[simp]
lemma _root_.Monoid.PushoutI.congr_symm_of (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) (i : ι) (g' : G' i) :
    (PushoutI.congr e eH h).symm (PushoutI.of i g') = PushoutI.of i ((e i).symm g') := by
  simp [PushoutI.congr, MonoidHom.toMulEquiv]

@[simp]
lemma _root_.Monoid.PushoutI.congr_symm_base (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) (x' : H') :
    (PushoutI.congr e eH h).symm (PushoutI.base φ' x') = PushoutI.base φ (eH.symm x') := by
  simp [PushoutI.congr, MonoidHom.toMulEquiv]

lemma _root_.Monoid.PushoutI.congr_toMonoidHom (e : ∀ i, G i ≃* G' i) (eH : H ≃* H')
    (h : ∀ i, (e i).toMonoidHom.comp (φ i) = (φ' i).comp eH.toMonoidHom) :
    (PushoutI.congr e eH h).toMonoidHom =
      PushoutI.congrHom (fun i => (e i).toMonoidHom) eH.toMonoidHom h := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
