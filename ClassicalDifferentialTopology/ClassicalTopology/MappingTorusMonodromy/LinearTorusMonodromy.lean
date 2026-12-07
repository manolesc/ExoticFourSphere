import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Matrix.Basic
import ClassicalDifferentialTopology.UnitriangularIntegerMatrix
import ClassicalDifferentialTopology.HomologyAndMappingTori.MappingTorus

noncomputable section

open Set Function Topology Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap

section

variable (ι : Type) [Fintype ι]

def linearTorusMap (A : Matrix ι ι ℤ) : C(ι → AddCircle (1 : ℝ), ι → AddCircle (1 : ℝ)) :=
  ⟨fun y i => ∑ j, A i j • y j, by fun_prop⟩

lemma linearTorusMap_apply (A : Matrix ι ι ℤ) (y : ι → AddCircle (1 : ℝ)) (i : ι) : linearTorusMap ι A y i = ∑ j, A i j • y j := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap

namespace ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy

open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap ClassicalDifferentialTopology.HomologyAndMappingTori

section

variable (ι : Type) [Fintype ι]

lemma linearTorusMap_mul (A B : Matrix ι ι ℤ) (y : ι → AddCircle (1 : ℝ)) :
    linearTorusMap ι (A * B) y = linearTorusMap ι A (linearTorusMap ι B y) := by
  funext i
  simp only [linearTorusMap_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

lemma linearTorusMap_one (y : ι → AddCircle (1 : ℝ)) : linearTorusMap ι (1 : Matrix ι ι ℤ) y = y := by
  funext i
  rw [linearTorusMap_apply, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

def linearTorusHomeomorph (A Ainv : Matrix ι ι ℤ) (h : Ainv * A = 1 ∧ A * Ainv = 1) :
    (ι → AddCircle (1 : ℝ)) ≃ₜ (ι → AddCircle (1 : ℝ)) where
  toFun := linearTorusMap ι A
  invFun := linearTorusMap ι Ainv
  left_inv y := by show linearTorusMap ι Ainv (linearTorusMap ι A y) = y; rw [← linearTorusMap_mul, h.1, linearTorusMap_one]
  right_inv y := by show linearTorusMap ι A (linearTorusMap ι Ainv y) = y; rw [← linearTorusMap_mul, h.2, linearTorusMap_one]
  continuous_toFun := (linearTorusMap ι A).continuous
  continuous_invFun := (linearTorusMap ι Ainv).continuous

@[simp] lemma coe_linearTorusHomeomorph (A Ainv : Matrix ι ι ℤ) (h) : ⇑(linearTorusHomeomorph ι A Ainv h) = linearTorusMap ι A := rfl

end

def monodromyMatrix : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![0, 1, 0; -1, -1, 0; 1, 0, 1]
  | 1 => !![0, 1, 0; -1, 0, 0; 1, 0, 1]

def monodromyMatrixInv : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![-1, -1, 0; 1, 0, 0; 1, 1, 1]
  | 1 => !![0, -1, 0; 1, 0, 0; 0, 1, 1]

lemma monodromyMatrixInv_mul_and_mul_monodromyMatrixInv (j : Fin 2) : monodromyMatrixInv j * monodromyMatrix j = 1 ∧ monodromyMatrix j * monodromyMatrixInv j = 1 := by
  fin_cases j <;> exact ⟨by decide, by decide⟩

def monodromyHomeomorph (j : Fin 2) : (Fin 3 → AddCircle (1 : ℝ)) ≃ₜ (Fin 3 → AddCircle (1 : ℝ)) :=
  linearTorusHomeomorph (Fin 3) (monodromyMatrix j) (monodromyMatrixInv j) (monodromyMatrixInv_mul_and_mul_monodromyMatrixInv j)

theorem coe_monodromyHomeomorph (j : Fin 2) : ⇑(monodromyHomeomorph j) = linearTorusMap (Fin 3) (monodromyMatrix j) := rfl

section

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

lemma mappingTorus_mk_eq_mk_sub_one (x : F) (t : ℝ) : (Quot.mk (mappingTorusRel φ) (x, t) : TwistedProductQuotient φ) = Quot.mk _ (φ x, t - 1) :=
  Quot.sound rfl

def mappingTorusToSymm : TwistedProductQuotient φ → TwistedProductQuotient φ.symm :=
  Quot.lift (fun p => Quot.mk _ (p.1, -p.2)) (by
    rintro a b rfl
    show Quot.mk _ (a.1, -a.2) = Quot.mk _ (φ a.1, -(a.2 - 1))
    have : (Quot.mk (mappingTorusRel φ.symm) (φ a.1, -(a.2 - 1)) : TwistedProductQuotient φ.symm) =
        Quot.mk _ (φ.symm (φ a.1), -(a.2 - 1) - 1) := Quot.sound rfl
    rw [this, Homeomorph.symm_apply_apply]; congr 2; ring)

@[simp] lemma mappingTorusToSymm_mk (p : F × ℝ) : mappingTorusToSymm φ (Quot.mk _ p) = Quot.mk _ (p.1, -p.2) := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy
