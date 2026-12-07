import FourManifoldQuotient.CellHolonomy.StandardGaugeExistence
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set unitInterval Real

namespace FourManifoldQuotient
namespace GenericLocusWinding

theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp

noncomputable def argLift {a b : Circle} (γ : Path a b) : C(I, ℝ) :=
  isCoveringMap_circleExp.liftPath γ.toContinuousMap (Complex.arg a) (γ.source.trans (Circle.exp_arg a).symm)

theorem circleExp_argLift {a b : Circle} (γ : Path a b) (t : I) : Circle.exp (argLift γ t) = γ t :=
  congrFun (isCoveringMap_circleExp.liftPath_lifts γ.toContinuousMap _ _) t

theorem argLift_zero {a b : Circle} (γ : Path a b) : argLift γ 0 = Complex.arg a :=
  isCoveringMap_circleExp.liftPath_zero _ _ _

theorem angleTurns_eq_of_eq_add_int_mul_two_pi (θ θ' : C(I, ℝ)) (m : ℤ) (h : ∀ t, θ t = θ' t + m * (2 * π)) :
    angleTurns θ = angleTurns θ' := by
  unfold angleTurns
  have e : ∀ x : ℝ, (x + m * (2 * π)) / (2 * π) = x / (2 * π) + m := fun x => by
    field_simp
  rw [h, h, e, e, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

theorem angleTurns_eq_angleTurns_argLift {a b : Circle} (γ : Path a b) (θ : C(I, ℝ)) (hθ : ∀ t, Circle.exp (θ t) = γ t) :
    angleTurns θ = angleTurns (argLift γ) := by
  have h0 : Circle.exp (θ 0) = Circle.exp (Complex.arg a) := by
    rw [hθ 0, γ.source, Circle.exp_arg]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0
  let θ' : C(I, ℝ) := ⟨fun t => θ t - m * (2 * π), by fun_prop⟩
  have e : θ' = argLift γ := by
    refine (isCoveringMap_circleExp.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · show Circle.exp (θ t - m * (2 * π)) = γ t
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
      exact hθ t
    · show θ 0 - m * (2 * π) = _
      rw [hm]; ring
  rw [← e]
  exact angleTurns_eq_of_eq_add_int_mul_two_pi θ θ' m (fun t => by simp [θ'])

noncomputable def pathTurns {a b : Circle} (γ : Path a b) : ℤ := angleTurns (argLift γ)

theorem pathTurns_eq_angleTurns {a b : Circle} (γ : Path a b) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = γ t) : pathTurns γ = angleTurns θ := (angleTurns_eq_angleTurns_argLift γ θ hθ).symm

theorem pathTurns_eq_of_homotopic {a b : Circle} {γ δ : Path a b} (h : γ.Homotopic δ) :
    pathTurns γ = pathTurns δ := by
  unfold pathTurns angleTurns
  have e1 : argLift γ 1 = argLift δ 1 := isCoveringMap_circleExp.liftPath_apply_one_eq_of_homotopicRel h _ _ _
  rw [e1, argLift_zero, argLift_zero]

theorem pathTurns_trans {a b c : Circle} (γ : Path a b) (δ : Path b c) :
    pathTurns (γ.trans δ) = pathTurns γ + pathTurns δ := by
  have hΓ1 : δ.toContinuousMap 0 = Circle.exp (argLift γ 1) := by
    show δ 0 = _
    rw [circleExp_argLift γ 1, δ.source, γ.target]
  let Δ := isCoveringMap_circleExp.liftPath δ.toContinuousMap (argLift γ 1) hΓ1
  have hΔ : ∀ t, Circle.exp (Δ t) = δ t := fun t => congrFun (isCoveringMap_circleExp.liftPath_lifts _ _ _) t
  have hΔ0 : Δ 0 = argLift γ 1 := isCoveringMap_circleExp.liftPath_zero _ _ _
  let P1 : Path (argLift γ 0) (argLift γ 1) := { toContinuousMap := argLift γ, source' := rfl, target' := rfl }
  let PΔ : Path (argLift γ 1) (Δ 1) := { toContinuousMap := Δ, source' := hΔ0, target' := rfl }
  let Θ := P1.trans PΔ
  have hΘ : ∀ t, Circle.exp (Θ.toContinuousMap t) = (γ.trans δ) t := by
    intro t
    show Circle.exp (Θ t) = _
    simp only [Θ, Path.trans_apply]
    split_ifs
    · exact circleExp_argLift γ _
    · exact hΔ _
  rw [pathTurns_eq_angleTurns _ _ hΘ, pathTurns_eq_angleTurns δ Δ hΔ]
  show angleTurns Θ.toContinuousMap = angleTurns (argLift γ) + angleTurns Δ
  unfold angleTurns
  have e0 : Θ.toContinuousMap 0 = argLift γ 0 := Θ.source
  have e1 : Θ.toContinuousMap 1 = Δ 1 := Θ.target
  rw [e0, e1, hΔ0]
  ring

variable {G : Type} [Group G]

noncomputable def powTurnsHolonomy (c : G) : Holonomy Circle G where
  toFun γ := c ^ pathTurns γ
  eq_of_homotopic h := by rw [pathTurns_eq_of_homotopic h]
  map_trans γ δ := by rw [pathTurns_trans, zpow_add]

end GenericLocusWinding
end FourManifoldQuotient
