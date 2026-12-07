import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.UnitChargeBlockCriterion
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem commute_infinitesimalAction_of_commute_groupAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (c : V →L[ℝ] V)
    (hact : ∀ g, c * P.groupAction g = P.groupAction g * c) (ξ : InfinitesimalGaugeAlgebra r s) :
    c * P.infinitesimalAction ξ = P.infinitesimalAction ξ * c := by
  have hd : DifferentiableAt ℝ P.groupAction 1 := (hP.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have hD : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) 1 := hd.hasFDerivAt
  let Lc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.mul ℝ (V →L[ℝ] V) c
  let Rc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip c
  have h1 : HasFDerivAt (fun g => c * P.groupAction g) (Lc ∘L fderiv ℝ P.groupAction 1) 1 := Lc.hasFDerivAt.comp 1 hD
  have h2 : HasFDerivAt (fun g => P.groupAction g * c) (Rc ∘L fderiv ℝ P.groupAction 1) 1 := Rc.hasFDerivAt.comp 1 hD
  have heq : (fun g => c * P.groupAction g) = fun g => P.groupAction g * c := funext hact
  rw [heq] at h1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction, Lc, Rc] using this

theorem commute_one_mulSingle (b : Fin s) (z : ℂ) (g : GaugeAmbientAlgebra r s) :
    ((1 : Fin r → ℍ), Pi.mulSingle b z) * g = g * ((1 : Fin r → ℍ), Pi.mulSingle b z) :=
  Prod.ext (by simp) (funext fun _ => mul_comm _ _)

theorem one_mulSingle_mul_one_mulSingle (b : Fin s) (z w : ℂ) :
    ((1 : Fin r → ℍ), Pi.mulSingle b z) * ((1 : Fin r → ℍ), Pi.mulSingle b w) =
      ((1 : Fin r → ℍ), (Pi.mulSingle b (z * w) : Fin s → ℂ)) :=
  Prod.ext (by simp) (funext fun c => by rcases eq_or_ne c b with rfl | h <;> simp [*])

theorem eq_zero_of_add_eq_self {R : Type*} [Ring R] {a b : R} (h : a + b = a) : b = 0 := by
  calc b = (a + b) - a := by abel
    _ = 0 := by rw [h, sub_self]

theorem isUnitChargeBlock_of_phase (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (b : Fin s) (π : V →L[ℝ] V)
    (idem : π * π = π) (symm : ∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫) (hq : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π)
    (hact : ∀ g, π * P.groupAction g = P.groupAction g * π)
    (phase : ∀ z : ℂ, P.groupAction (1, Pi.mulSingle b z) =
      (1 - π) + z.re • π + z.im • P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) :
    P.IsUnitChargeBlock b π := by
  set J := P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) with hJ
  have hI : P.groupAction (1, Pi.mulSingle b Complex.I) = (1 - π) + J := by rw [phase]; simp
  have h0 : P.groupAction (1, Pi.mulSingle b 0) = 1 - π := by rw [phase]; simp
  have hm1 : P.groupAction (1, Pi.mulSingle b (-1)) = (1 - π) - π := by
    rw [phase]; simp [sub_eq_add_neg]
  have hmul : ∀ z w : ℂ, P.groupAction (1, Pi.mulSingle b z) * P.groupAction (1, Pi.mulSingle b w) =
      P.groupAction (1, Pi.mulSingle b (z * w)) := fun z w => by
    rw [← hP.groupAction_mul]; exact congrArg P.groupAction (one_mulSingle_mul_one_mulSingle b z w)
  have p2 : (1 - π) * (1 - π) = 1 - π := by
    rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]
  have hA : (1 - π) * J = 0 := by
    have E := hmul 0 Complex.I
    rw [zero_mul, h0, hI, mul_add, p2] at E
    exact eq_zero_of_add_eq_self E
  have hB : J * (1 - π) = 0 := by
    have E := hmul Complex.I 0
    rw [mul_zero, h0, hI, add_mul, p2] at E
    exact eq_zero_of_add_eq_self E
  have hJp : J * π = J := by
    have : J - J * π = 0 := by rw [← hB, mul_sub, mul_one]
    exact (sub_eq_zero.1 this).symm
  have hJJ : J * J = -π := by
    have E := hmul Complex.I Complex.I
    rw [Complex.I_mul_I, hI, hm1, mul_add, add_mul, add_mul, p2, hA, hB] at E
    calc J * J = (1 - π + 0 + (0 + J * J)) - (1 - π) := by abel
      _ = -π := by rw [E]; abel
  have hJact : ∀ g, J * P.groupAction g = P.groupAction g * J := fun g => by
    have E : P.groupAction g * P.groupAction (1, Pi.mulSingle b Complex.I) = P.groupAction (1, Pi.mulSingle b Complex.I) * P.groupAction g := by
      rw [← hP.groupAction_mul, ← hP.groupAction_mul, commute_one_mulSingle]
    have E2 : P.groupAction g * (1 - π) = (1 - π) * P.groupAction g := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hact]
    rw [hI, mul_add, add_mul, E2] at E
    calc J * P.groupAction g = ((1 - π) * P.groupAction g + J * P.groupAction g) - (1 - π) * P.groupAction g := by abel
      _ = P.groupAction g * J := by rw [← E]; abel
  have hrho := commute_infinitesimalAction_of_commute_groupAction P hP π hact
  have hπx : ∀ T : V →L[ℝ] V, π * T = T * π → ∀ x, T (π x) = π (T x) :=
    fun T h x => (ContinuousLinearMap.ext_iff.1 h x).symm
  have hππ : ∀ x, π (π x) = π x := fun x => ContinuousLinearMap.ext_iff.1 idem x
  have cross1 : ∀ a x y, P.polarizedMomentMap a (π x) (y - π y) = 0 := fun a x y => by
    refine ext_inner_right ℝ fun ξ => ?_
    rw [QuaternionicRepresentation.inner_polarizedMomentMap, inner_zero_left, hπx _ (hrho ξ), hπx _ (hq _), symm, map_sub, hππ, sub_self,
      inner_zero_right]
  have cross2 : ∀ a x y, P.polarizedMomentMap a (x - π x) (π y) = 0 := fun a x y => by
    refine ext_inner_right ℝ fun ξ => ?_
    rw [QuaternionicRepresentation.inner_polarizedMomentMap, inner_zero_left, ← symm, ← hπx _ (hq _), ← hπx _ (hrho ξ), map_sub, hππ,
      sub_self, map_zero, map_zero, inner_zero_left]
  refine ⟨idem, symm, hq, hact, hrho, hJJ, hJp, hJact, commute_infinitesimalAction_of_commute_groupAction P hP J (fun g => hJact g), phase,
    fun a v w => ?_⟩
  calc P.polarizedMomentMap a v w = P.polarizedMomentMap a (π v + (v - π v)) (π w + (w - π w)) := by
        rw [add_sub_cancel, add_sub_cancel]
    _ = _ := by simp only [map_add, ContinuousLinearMap.add_apply, cross1, cross2, add_zero, zero_add]

end MonopoleEquations.UnitChargeBlockCriterion
