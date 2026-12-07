import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.BlockOperator

open ContinuousLinearMap

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

def blockMap (A : Y →L[ℝ] Y) (B : Z →L[ℝ] Y) (C : Y →L[ℝ] Z) (D : Z →L[ℝ] Z) :
    (Y × Z) →L[ℝ] (Y × Z) :=
  (A.coprod B).prod (C.coprod D)

section

variable (A : Y →L[ℝ] Y) (B : Z →L[ℝ] Y) (C : Y →L[ℝ] Z) (D : Z →L[ℝ] Z)

@[simp] theorem blockMap_mk (y : Y) (z : Z) :
    blockMap A B C D (y, z) = (A y + B z, C y + D z) := rfl

theorem blockMap_apply (p : Y × Z) :
    blockMap A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := rfl

theorem fst_blockMap (p : Y × Z) : (blockMap A B C D p).1 = A p.1 + B p.2 := rfl

theorem snd_blockMap (p : Y × Z) : (blockMap A B C D p).2 = C p.1 + D p.2 := rfl

@[simp] theorem fst_comp_blockMap_comp_inl : fst ℝ Y Z ∘L blockMap A B C D ∘L inl ℝ Y Z = A := by
  ext y; simp

@[simp] theorem fst_comp_blockMap_comp_inr : fst ℝ Y Z ∘L blockMap A B C D ∘L inr ℝ Y Z = B := by
  ext z; simp

@[simp] theorem snd_comp_blockMap_comp_inl : snd ℝ Y Z ∘L blockMap A B C D ∘L inl ℝ Y Z = C := by
  ext y; simp

@[simp] theorem snd_comp_blockMap_comp_inr : snd ℝ Y Z ∘L blockMap A B C D ∘L inr ℝ Y Z = D := by
  ext z; simp

end

theorem blockMap_blocks (M : (Y × Z) →L[ℝ] (Y × Z)) :
    blockMap (fst ℝ Y Z ∘L M ∘L inl ℝ Y Z) (fst ℝ Y Z ∘L M ∘L inr ℝ Y Z)
      (snd ℝ Y Z ∘L M ∘L inl ℝ Y Z) (snd ℝ Y Z ∘L M ∘L inr ℝ Y Z) = M := by
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ => ?_
  have h : M (y, z) = M (y, 0) + M (0, z) := by rw [← map_add]; simp
  rw [h]
  ext <;> simp

@[simp] theorem blockMap_id : blockMap (.id ℝ Y) 0 0 (.id ℝ Z) = .id ℝ (Y × Z) := by
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ => ?_
  simp

theorem injective_blockMap_diag_iff (A : Y →L[ℝ] Y) (D : Z →L[ℝ] Z) :
    Function.Injective (blockMap A 0 0 D) ↔ Function.Injective A ∧ Function.Injective D := by
  refine ⟨fun h => ⟨fun y y' hy => ?_, fun z z' hz => ?_⟩, fun ⟨hA, hD⟩ => ?_⟩
  · have := @h (y, 0) (y', 0) (by simp [hy])
    exact congrArg Prod.fst this
  · have := @h (0, z) (0, z') (by simp [hz])
    exact congrArg Prod.snd this
  · rintro ⟨y, z⟩ ⟨y', z'⟩ hp
    simp only [blockMap_mk, zero_apply, add_zero, zero_add, Prod.mk.injEq] at hp
    exact Prod.ext (hA hp.1) (hD hp.2)

theorem surjective_blockMap_diag_iff (A : Y →L[ℝ] Y) (D : Z →L[ℝ] Z) :
    Function.Surjective (blockMap A 0 0 D) ↔ Function.Surjective A ∧ Function.Surjective D := by
  refine ⟨fun h => ⟨fun y => ?_, fun z => ?_⟩, fun ⟨hA, hD⟩ => ?_⟩
  · obtain ⟨p, hp⟩ := h (y, 0)
    exact ⟨p.1, by simpa [fst_blockMap] using congrArg Prod.fst hp⟩
  · obtain ⟨p, hp⟩ := h (0, z)
    exact ⟨p.2, by simpa [snd_blockMap] using congrArg Prod.snd hp⟩
  · rintro ⟨y, z⟩
    obtain ⟨y', rfl⟩ := hA y
    obtain ⟨z', rfl⟩ := hD z
    exact ⟨(y', z'), by simp⟩

theorem bijective_blockMap_diag_iff (A : Y →L[ℝ] Y) (D : Z →L[ℝ] Z) :
    Function.Bijective (blockMap A 0 0 D) ↔ Function.Bijective A ∧ Function.Bijective D := by
  rw [Function.Bijective, injective_blockMap_diag_iff, surjective_blockMap_diag_iff]
  unfold Function.Bijective
  tauto

def lowerShear (E : Y →L[ℝ] Z) : (Y × Z) →L[ℝ] (Y × Z) := blockMap (.id ℝ Y) 0 E (.id ℝ Z)

def upperShear (F : Z →L[ℝ] Y) : (Y × Z) →L[ℝ] (Y × Z) := blockMap (.id ℝ Y) F 0 (.id ℝ Z)

section

variable (E E' : Y →L[ℝ] Z) (F F' : Z →L[ℝ] Y)

theorem lowerShear_def : lowerShear E = blockMap (.id ℝ Y) 0 E (.id ℝ Z) := rfl

theorem upperShear_def : upperShear F = blockMap (.id ℝ Y) F 0 (.id ℝ Z) := rfl

@[simp] theorem lowerShear_mk (y : Y) (z : Z) : lowerShear E (y, z) = (y, E y + z) := by
  simp [lowerShear]

@[simp] theorem upperShear_mk (y : Y) (z : Z) : upperShear F (y, z) = (y + F z, z) := by
  simp [upperShear]

theorem lowerShear_comp : lowerShear E ∘L lowerShear E' = lowerShear (E + E') := by
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ => ?_
  simp only [coe_comp', Function.comp_apply, lowerShear_mk, add_apply, Prod.mk.injEq]
  exact ⟨trivial, by abel⟩

theorem upperShear_comp : upperShear F ∘L upperShear F' = upperShear (F + F') := by
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ => ?_
  simp only [coe_comp', Function.comp_apply, upperShear_mk, add_apply, Prod.mk.injEq]
  exact ⟨by abel, trivial⟩

@[simp] theorem lowerShear_zero : lowerShear (0 : Y →L[ℝ] Z) = .id ℝ (Y × Z) := by
  simp [lowerShear]

@[simp] theorem upperShear_zero : upperShear (0 : Z →L[ℝ] Y) = .id ℝ (Y × Z) := by
  simp [upperShear]

theorem lowerShear_comp_neg : lowerShear E ∘L lowerShear (-E) = .id ℝ (Y × Z) := by
  rw [lowerShear_comp, add_neg_cancel, lowerShear_zero]

theorem lowerShear_neg_comp : lowerShear (-E) ∘L lowerShear E = .id ℝ (Y × Z) := by
  rw [lowerShear_comp, neg_add_cancel, lowerShear_zero]

theorem upperShear_comp_neg : upperShear F ∘L upperShear (-F) = .id ℝ (Y × Z) := by
  rw [upperShear_comp, add_neg_cancel, upperShear_zero]

theorem upperShear_neg_comp : upperShear (-F) ∘L upperShear F = .id ℝ (Y × Z) := by
  rw [upperShear_comp, neg_add_cancel, upperShear_zero]

def lowerShearEquiv : (Y × Z) ≃L[ℝ] (Y × Z) :=
  ContinuousLinearEquiv.equivOfInverse' (lowerShear E) (lowerShear (-E)) (lowerShear_comp_neg E)
    (lowerShear_neg_comp E)

def upperShearEquiv : (Y × Z) ≃L[ℝ] (Y × Z) :=
  ContinuousLinearEquiv.equivOfInverse' (upperShear F) (upperShear (-F)) (upperShear_comp_neg F)
    (upperShear_neg_comp F)

@[simp] theorem coe_lowerShearEquiv : (lowerShearEquiv E : (Y × Z) →L[ℝ] (Y × Z)) = lowerShear E :=
  rfl

@[simp] theorem coe_upperShearEquiv : (upperShearEquiv F : (Y × Z) →L[ℝ] (Y × Z)) = upperShear F :=
  rfl

@[simp] theorem lowerShearEquiv_apply (p : Y × Z) : lowerShearEquiv E p = lowerShear E p := rfl

@[simp] theorem upperShearEquiv_apply (p : Y × Z) : upperShearEquiv F p = upperShear F p := rfl

@[simp] theorem lowerShearEquiv_symm_apply (p : Y × Z) :
    (lowerShearEquiv E).symm p = lowerShear (-E) p := rfl

@[simp] theorem upperShearEquiv_symm_apply (p : Y × Z) :
    (upperShearEquiv F).symm p = upperShear (-F) p := rfl

theorem coe_lowerShearEquiv_symm :
    ((lowerShearEquiv E).symm : (Y × Z) →L[ℝ] (Y × Z)) = lowerShear (-E) := rfl

theorem coe_upperShearEquiv_symm :
    ((upperShearEquiv F).symm : (Y × Z) →L[ℝ] (Y × Z)) = upperShear (-F) := rfl

end

theorem bijective_of_surjective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : V →L[ℝ] V} (hT : Function.Surjective T) :
    Function.Bijective T :=
  ⟨(LinearMap.injective_iff_surjective (f := (T : V →ₗ[ℝ] V))).2 hT, hT⟩

def equivOfBijective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] (T : V →L[ℝ] W)
    (hT : Function.Bijective T) : V ≃L[ℝ] W :=
  (LinearEquiv.ofBijective (T : V →ₗ[ℝ] W) hT).toContinuousLinearEquiv

@[simp] theorem equivOfBijective_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] (T : V →L[ℝ] W)
    (hT : Function.Bijective T) (v : V) : equivOfBijective T hT v = T v := rfl

@[simp] theorem coe_equivOfBijective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] (T : V →L[ℝ] W)
    (hT : Function.Bijective T) : (equivOfBijective T hT : V →L[ℝ] W) = T := by
  ext v; rfl

section

variable (A : Y →L[ℝ] Y) (B : Z →L[ℝ] Y) (C : Y →L[ℝ] Z) (D : Z →L[ℝ] Z) (Dinv : Z ≃L[ℝ] Z)

def blockComplement : Y →L[ℝ] Y := A - B ∘L (Dinv.symm : Z →L[ℝ] Z) ∘L C

theorem blockComplement_def : blockComplement A B C Dinv = A - B ∘L (Dinv.symm : Z →L[ℝ] Z) ∘L C := rfl

@[simp] theorem blockComplement_apply (y : Y) : blockComplement A B C Dinv y = A y - B (Dinv.symm (C y)) := rfl

theorem upperShear_comp_blockMap_comp_lowerShear (hD : (Dinv : Z →L[ℝ] Z) = D) :
    upperShear (-(B ∘L (Dinv.symm : Z →L[ℝ] Z))) ∘L blockMap A B C D ∘L
        lowerShear (-((Dinv.symm : Z →L[ℝ] Z) ∘L C)) =
      blockMap (blockComplement A B C Dinv) 0 0 D := by
  subst hD
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ => ?_
  simp only [coe_comp', Function.comp_apply, lowerShear_mk, upperShear_mk, blockMap_mk, neg_apply,
    ContinuousLinearEquiv.coe_coe, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply,
    blockComplement_apply, zero_apply, add_zero, zero_add, Prod.mk.injEq]
  constructor
  · rw [ContinuousLinearEquiv.symm_apply_apply]; abel
  · abel

theorem blockMap_eq_shear_diag_shear (hD : (Dinv : Z →L[ℝ] Z) = D) :
    blockMap A B C D =
      upperShear (B ∘L (Dinv.symm : Z →L[ℝ] Z)) ∘L blockMap (blockComplement A B C Dinv) 0 0 D ∘L
        lowerShear ((Dinv.symm : Z →L[ℝ] Z) ∘L C) := by
  rw [← upperShear_comp_blockMap_comp_lowerShear A B C D Dinv hD]
  simp only [← comp_assoc, upperShear_comp_neg, id_comp]
  simp only [comp_assoc, lowerShear_neg_comp, comp_id]

theorem bijective_blockComplement (hM : Function.Bijective (blockMap A B C D)) (hD : (Dinv : Z →L[ℝ] Z) = D) :
    Function.Bijective (blockComplement A B C Dinv) := by
  have hdiag : Function.Bijective (blockMap (blockComplement A B C Dinv) 0 0 D) := by
    rw [← upperShear_comp_blockMap_comp_lowerShear A B C D Dinv hD, coe_comp', coe_comp']
    exact (upperShearEquiv _).bijective.comp (hM.comp (lowerShearEquiv _).bijective)
  exact ((bijective_blockMap_diag_iff _ _).1 hdiag).1

def blockComplementInv (M : (Y × Z) ≃L[ℝ] (Y × Z)) : Y →L[ℝ] Y :=
  fst ℝ Y Z ∘L (lowerShear ((Dinv.symm : Z →L[ℝ] Z) ∘L C) ∘L (M.symm : (Y × Z) →L[ℝ] (Y × Z)) ∘L
    upperShear (B ∘L (Dinv.symm : Z →L[ℝ] Z))) ∘L inl ℝ Y Z

def blockComplementEquiv (M : (Y × Z) ≃L[ℝ] (Y × Z)) (hM : (M : (Y × Z) →L[ℝ] (Y × Z)) = blockMap A B C D)
    (hD : (Dinv : Z →L[ℝ] Z) = D) : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse (blockComplement A B C Dinv) (blockComplementInv B C Dinv M)
    (by
      intro y
      have hfac := blockMap_eq_shear_diag_shear A B C D Dinv hD
      have key : (lowerShear ((Dinv.symm : Z →L[ℝ] Z) ∘L C) ∘L (M.symm : (Y × Z) →L[ℝ] (Y × Z)) ∘L
          upperShear (B ∘L (Dinv.symm : Z →L[ℝ] Z))) (blockMap (blockComplement A B C Dinv) 0 0 D (y, 0)) =
          (y, 0) := by
        have h1 : M (lowerShear (-((Dinv.symm : Z →L[ℝ] Z) ∘L C)) (y, 0)) =
            upperShear (B ∘L (Dinv.symm : Z →L[ℝ] Z)) (blockMap (blockComplement A B C Dinv) 0 0 D (y, 0)) := by
          have := congrArg (fun T : (Y × Z) →L[ℝ] (Y × Z) => T (lowerShear (-((Dinv.symm : Z →L[ℝ] Z) ∘L C)) (y, 0))) hfac
          simp only [coe_comp', Function.comp_apply] at this
          rw [← ContinuousLinearEquiv.coe_coe, hM, this, ← Function.comp_apply (f := lowerShear _),
            ← coe_comp', lowerShear_comp, add_neg_cancel, lowerShear_zero, coe_id', id]
        simp only [coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe]
        rw [← h1, ContinuousLinearEquiv.symm_apply_apply, ← Function.comp_apply (f := lowerShear _),
          ← coe_comp', lowerShear_comp, add_neg_cancel, lowerShear_zero, coe_id', id]
      have := congrArg Prod.fst key
      simpa [blockComplementInv] using this)
    (by
      intro y
      have hfac := blockMap_eq_shear_diag_shear A B C D Dinv hD
      set G := lowerShear ((Dinv.symm : Z →L[ℝ] Z) ∘L C) ∘L (M.symm : (Y × Z) →L[ℝ] (Y × Z)) ∘L
          upperShear (B ∘L (Dinv.symm : Z →L[ℝ] Z)) with hG
      have key : blockMap (blockComplement A B C Dinv) 0 0 D (G (y, 0)) = (y, 0) := by
        have hdiag : blockMap (blockComplement A B C Dinv) 0 0 D =
            upperShear (-(B ∘L (Dinv.symm : Z →L[ℝ] Z))) ∘L (M : (Y × Z) →L[ℝ] (Y × Z)) ∘L
              lowerShear (-((Dinv.symm : Z →L[ℝ] Z) ∘L C)) := by
          rw [hM]; exact (upperShear_comp_blockMap_comp_lowerShear A B C D Dinv hD).symm
        rw [hdiag, hG]
        simp only [coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe]
        rw [← Function.comp_apply (f := lowerShear _) (g := lowerShear _), ← coe_comp',
          lowerShear_comp, neg_add_cancel, lowerShear_zero, coe_id', id,
          ContinuousLinearEquiv.apply_symm_apply,
          ← Function.comp_apply (f := upperShear _) (g := upperShear _), ← coe_comp',
          upperShear_comp, neg_add_cancel, upperShear_zero, coe_id', id]
      have h1 := congrArg Prod.fst key
      simp only [fst_blockMap, zero_apply, add_zero] at h1
      simpa [blockComplementInv, hG] using h1)

@[simp] theorem coe_blockComplementEquiv (M : (Y × Z) ≃L[ℝ] (Y × Z))
    (hM : (M : (Y × Z) →L[ℝ] (Y × Z)) = blockMap A B C D) (hD : (Dinv : Z →L[ℝ] Z) = D) :
    (blockComplementEquiv A B C D Dinv M hM hD : Y →L[ℝ] Y) = blockComplement A B C Dinv := rfl

@[simp] theorem blockComplementEquiv_apply (M : (Y × Z) ≃L[ℝ] (Y × Z))
    (hM : (M : (Y × Z) →L[ℝ] (Y × Z)) = blockMap A B C D) (hD : (Dinv : Z →L[ℝ] Z) = D) (y : Y) :
    blockComplementEquiv A B C D Dinv M hM hD y = A y - B (Dinv.symm (C y)) := rfl

theorem blockComplementEquiv_symm_apply (M : (Y × Z) ≃L[ℝ] (Y × Z))
    (hM : (M : (Y × Z) →L[ℝ] (Y × Z)) = blockMap A B C D) (hD : (Dinv : Z →L[ℝ] Z) = D) (y : Y) :
    (blockComplementEquiv A B C D Dinv M hM hD).symm y = blockComplementInv B C Dinv M y := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.BlockOperator

end
