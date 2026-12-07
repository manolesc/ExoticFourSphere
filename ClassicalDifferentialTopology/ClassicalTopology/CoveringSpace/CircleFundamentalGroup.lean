import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.DeckTransformation
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open AddSubgroup

namespace ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

def intToZMultiples (p : ℝ) : ℤ →+ zmultiples p where
  toFun n := ⟨n • p, n, rfl⟩
  map_zero' := by ext; simp
  map_add' m n := by ext; simp [add_mul]

lemma intToZMultiples_bijective (p : ℝ) (hp : p ≠ 0) :
    Function.Bijective (intToZMultiples p) :=
  ⟨fun m n h => by
      have h : (m : ℝ) * p = n * p := by
        simpa [intToZMultiples, zsmul_eq_mul] using congrArg Subtype.val h
      exact_mod_cast mul_right_cancel₀ hp h,
    fun ⟨x, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩

def intEquivZMultiples (p : ℝ) (hp : p ≠ 0) : ℤ ≃+ zmultiples p :=
  AddEquiv.ofBijective (intToZMultiples p) (intToZMultiples_bijective p hp)

lemma intEquivZMultiples_apply_coe (p : ℝ) (hp : p ≠ 0) (n : ℤ) :
    ((intEquivZMultiples p hp n : zmultiples p) : ℝ) = n • p := rfl

end ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

open ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

def AddCircle.fundamentalGroupMulEquivInt (p : ℝ) (hp : p ≠ 0) :
    FundamentalGroup (AddCircle p) 0 ≃* Multiplicative ℤ :=
  ((AddCircle.isAddQuotientCoveringMap_coe p).fundamentalGroupMulEquivOfComm (0 : ℝ)).trans
    (AddEquiv.toMultiplicative (intEquivZMultiples p hp).symm)

lemma AddCircle.fundamentalGroupMulEquivInt_mk_map (p : ℝ) (hp : p ≠ 0) (n : ℤ)
    (Γ : Path (0 : ℝ) (n • p)) :
    AddCircle.fundamentalGroupMulEquivInt p hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Γ.map (continuous_quotient_mk' : Continuous (QuotientAddGroup.mk : ℝ → AddCircle p))).cast
        rfl ((AddCircle.coe_eq_zero_iff p).mpr ⟨n, rfl⟩).symm))) =
      Multiplicative.ofAdd n := by
  have h := (AddCircle.isAddQuotientCoveringMap_coe p).fundamentalGroupMulEquivOfComm_mk_map (0 : ℝ)
    (intEquivZMultiples p hp n) (Γ.cast rfl (add_zero _))
  rw [AddCircle.fundamentalGroupMulEquivInt, MulEquiv.trans_apply]
  have h' := congrArg (AddEquiv.toMultiplicative (intEquivZMultiples p hp).symm) h
  refine (Eq.trans (by rfl) h').trans ?_
  show Multiplicative.ofAdd ((intEquivZMultiples p hp).symm (intEquivZMultiples p hp n)) = _
  rw [AddEquiv.symm_apply_apply]
