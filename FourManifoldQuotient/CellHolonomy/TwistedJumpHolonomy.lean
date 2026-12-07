import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

open Set unitInterval

namespace FourManifoldQuotient
namespace TwistedJump

noncomputable def twoPiFloor (θ : ℝ) : ℤ := ⌊θ / (2 * Real.pi)⌋

theorem twoPiFloor_add_int_mul (θ : ℝ) (k : ℤ) : twoPiFloor (θ + k * (2 * Real.pi)) = twoPiFloor θ + k := by
  unfold twoPiFloor
  rw [add_div, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  exact Int.floor_add_intCast _ _

noncomputable def twoPiCrossings (p : ComplexTwoSpace) (d : ℝ) : ℤ := twoPiFloor (Complex.arg p.1 + d) - twoPiFloor (Complex.arg p.1)

theorem twoPiCrossings_eq_of_exp_eq_phase {p : ComplexTwoSpace} {θ : ℝ} (h : Circle.exp θ = phase p.1) (d : ℝ) :
    twoPiCrossings p d = twoPiFloor (θ + d) - twoPiFloor θ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  unfold twoPiCrossings
  rw [hm, add_right_comm, twoPiFloor_add_int_mul, twoPiFloor_add_int_mul]; ring

theorem angleTurns_eq (θ : C(I, ℝ)) : angleTurns θ = twoPiFloor (θ 1) - twoPiFloor (θ 0) := rfl

theorem coe_phase {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / (‖z‖ : ℂ) := by
  have h : (‖z‖ : ℂ) * (phase z : ℂ) = z := by simp [phase, Circle.coe_exp]
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  field_simp
  rw [mul_comm]; exact h

theorem continuous_phase_comp {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f)
    (h0 : ∀ z, f z ≠ 0) : Continuous fun z => phase (f z) := by
  refine continuous_induced_rng.2 ?_
  refine (hf.div (Complex.continuous_ofReal.comp (continuous_norm.comp hf))
    (fun z => by simpa using h0 z)).congr (fun z => (coe_phase (h0 z)).symm)

theorem exists_continuous_lift_circleExp (f : C(I, Circle)) : ∃ θ : C(I, ℝ), ∀ t, Circle.exp (θ t) = f t := by
  obtain ⟨e, -, he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (f 0))
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts f e he.symm
  exact ⟨Γ, fun t => congrFun hΓ t⟩

open Classical in
noncomputable def extendByZero (n : ↥genericLocus → ℤ) (p : ComplexTwoSpace) : ℤ := if h : p ∈ genericLocus then n ⟨p, h⟩ else 0

theorem extendByZero_coe (n : ↥genericLocus → ℤ) (p : ↥genericLocus) : extendByZero n p.1 = n p := by
  unfold extendByZero; rw [dif_pos p.2]

variable {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} {G : Type} [Group G]

noncomputable def twistedJump (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (p q : ComplexTwoSpace) (d : ℝ) : G :=
  D.jump p q * D.tuple.third ^ (extendByZero n p - extendByZero n q - twoPiCrossings p d)

def HolonomyEqPowTurns (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) : Prop :=
  ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q) (θ : C(I, ℝ)),
    (∀ t, Circle.exp (θ t) = phase (γ t).1.1) → D.holonomy.toFun γ = D.tuple.third ^ (angleTurns θ - n p + n q)

noncomputable def familyPath {Z : Type} [TopologicalSpace Z] (hY : Y ⊆ genericLocus) (q : C(Z, ↥Y)) {z z' : Z} (sg : Path z z') :
    Path (⟨(q z).1, hY (q z).2⟩ : ↥genericLocus) ⟨(q z').1, hY (q z').2⟩ where
  toFun t := ⟨(q (sg t)).1, hY (q (sg t)).2⟩
  continuous_toFun := (continuous_subtype_val.comp (q.continuous.comp sg.continuous)).subtype_mk _
  source' := by simp
  target' := by simp

theorem twistedJump_eq_of_param (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n) (hc : ∀ a b : G, a * b = b * a)
    (hY : Y ⊆ genericLocus) (f : RelatedPairFamily Y R) (z z' : f.Param) :
    twistedJump D n (f.fst z) (f.snd z) (f.argChange z) = twistedJump D n (f.fst z') (f.snd z') (f.argChange z') := by
  let sg := PathConnectedSpace.somePath z z'
  have e0 : sg 0 = z := sg.source
  have e1 : sg 1 = z' := sg.target
  have hne : ∀ t, (f.fst (sg t)).1.1 ≠ 0 := fun t => (hY (f.fst (sg t)).2).1
  let c : C(I, Circle) := ⟨fun t => phase (f.fst (sg t)).1.1, continuous_phase_comp
    ((continuous_fst.comp continuous_subtype_val).comp (f.fst.continuous.comp sg.continuous)) hne⟩
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_circleExp c
  have hθa : ∀ t, Circle.exp (θ t) = phase (f.fst (sg t)).1.1 := hθ
  let θ' : C(I, ℝ) := ⟨fun t => θ t + f.argChange (sg t), θ.continuous.add (f.argChange.continuous.comp sg.continuous)⟩
  have hθb : ∀ t, Circle.exp (θ' t) = phase (f.snd (sg t)).1.1 := fun t => by
    show Circle.exp (θ t + f.argChange (sg t)) = _
    rw [Circle.exp_add, f.phase_snd_eq_exp_mul, hθa, mul_comm]
  have h1 : D.holonomy.toFun (familyPath hY f.fst sg) = D.tuple.third ^ (angleTurns θ - n ⟨(f.fst z).1, hY (f.fst z).2⟩
      + n ⟨(f.fst z').1, hY (f.fst z').2⟩) := hn (familyPath hY f.fst sg) θ hθa
  have h2 : D.holonomy.toFun (familyPath hY f.snd sg) = D.tuple.third ^ (angleTurns θ' - n ⟨(f.snd z).1, hY (f.snd z).2⟩
      + n ⟨(f.snd z').1, hY (f.snd z').2⟩) := hn (familyPath hY f.snd sg) θ' hθb
  have hj : D.holonomy.toFun (familyPath hY f.snd sg) = (D.jump (f.fst z).1 (f.snd z).1)⁻¹ * D.holonomy.toFun (familyPath hY f.fst sg) *
      D.jump (f.fst z').1 (f.snd z').1 :=
    D.toFun_eq_conj_jump (familyPath hY f.fst sg) (familyPath hY f.snd sg) (fun t => ⟨(f.fst (sg t)).2, (f.snd (sg t)).2, f.rel (sg t)⟩)
  have key : D.jump (f.fst z').1 (f.snd z').1 * D.holonomy.toFun (familyPath hY f.fst sg) =
      D.jump (f.fst z).1 (f.snd z).1 * D.holonomy.toFun (familyPath hY f.snd sg) := by
    rw [hc (D.jump (f.fst z').1 (f.snd z').1), hj]; group
  rw [h1, h2] at key
  have N0 : twoPiCrossings (f.fst z).1 (f.argChange z) = twoPiFloor (θ 0 + f.argChange z) - twoPiFloor (θ 0) :=
    twoPiCrossings_eq_of_exp_eq_phase (by rw [hθa 0, e0]) _
  have N1 : twoPiCrossings (f.fst z').1 (f.argChange z') = twoPiFloor (θ 1 + f.argChange z') - twoPiFloor (θ 1) :=
    twoPiCrossings_eq_of_exp_eq_phase (by rw [hθa 1, e1]) _
  have t1 : angleTurns θ = twoPiFloor (θ 1) - twoPiFloor (θ 0) := rfl
  have t2 : angleTurns θ' = twoPiFloor (θ 1 + f.argChange z') - twoPiFloor (θ 0 + f.argChange z) := by
    rw [angleTurns_eq]; show twoPiFloor (θ 1 + f.argChange (sg 1)) - twoPiFloor (θ 0 + f.argChange (sg 0)) = _; rw [e0, e1]
  have hext₁ : extendByZero n (f.fst z).1 = n ⟨(f.fst z).1, hY (f.fst z).2⟩ := extendByZero_coe n ⟨_, _⟩
  have hext₂ : extendByZero n (f.snd z).1 = n ⟨(f.snd z).1, hY (f.snd z).2⟩ := extendByZero_coe n ⟨_, _⟩
  have hext₃ : extendByZero n (f.fst z').1 = n ⟨(f.fst z').1, hY (f.fst z').2⟩ := extendByZero_coe n ⟨_, _⟩
  have hext₄ : extendByZero n (f.snd z').1 = n ⟨(f.snd z').1, hY (f.snd z').2⟩ := extendByZero_coe n ⟨_, _⟩
  unfold twistedJump
  rw [N0, N1, hext₁, hext₂, hext₃, hext₄]
  rw [t1, t2] at key
  set x := D.tuple.third
  calc D.jump (f.fst z).1 (f.snd z).1 * x ^ (n ⟨(f.fst z).1, hY (f.fst z).2⟩ - n ⟨(f.snd z).1, hY (f.snd z).2⟩
        - (twoPiFloor (θ 0 + f.argChange z) - twoPiFloor (θ 0)))
      = D.jump (f.fst z).1 (f.snd z).1 * x ^ (twoPiFloor (θ 1 + f.argChange z') - twoPiFloor (θ 0 + f.argChange z)
          - n ⟨(f.snd z).1, hY (f.snd z).2⟩ + n ⟨(f.snd z').1, hY (f.snd z').2⟩) *
          x ^ (n ⟨(f.fst z).1, hY (f.fst z).2⟩ - twoPiFloor (θ 1 + f.argChange z') - n ⟨(f.snd z').1, hY (f.snd z').2⟩
            + twoPiFloor (θ 0)) := by
        rw [mul_assoc, ← zpow_add]; congr 2; ring
    _ = D.jump (f.fst z').1 (f.snd z').1 * x ^ (twoPiFloor (θ 1) - twoPiFloor (θ 0) - n ⟨(f.fst z).1, hY (f.fst z).2⟩
          + n ⟨(f.fst z').1, hY (f.fst z').2⟩) *
          x ^ (n ⟨(f.fst z).1, hY (f.fst z).2⟩ - twoPiFloor (θ 1 + f.argChange z') - n ⟨(f.snd z').1, hY (f.snd z').2⟩
            + twoPiFloor (θ 0)) := by rw [key]
    _ = _ := by rw [mul_assoc, ← zpow_add]; congr 2; ring

noncomputable def twistedJumpOnFamily (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (f : RelatedPairFamily Y R) : G :=
  twistedJump D n (f.fst (PathConnectedSpace.nonempty : Nonempty f.Param).some)
    (f.snd (PathConnectedSpace.nonempty : Nonempty f.Param).some)
    (f.argChange (PathConnectedSpace.nonempty : Nonempty f.Param).some)

theorem twistedJump_eq_twistedJumpOnFamily_of_hasPair (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n) (hc : ∀ a b : G, a * b = b * a)
    (hY : Y ⊆ genericLocus) (f : RelatedPairFamily Y R) {p q : ComplexTwoSpace} {d : ℝ} (h : f.HasPair p q d) : twistedJump D n p q d = twistedJumpOnFamily D n f := by
  obtain ⟨z, rfl, rfl, rfl⟩ := h
  exact twistedJump_eq_of_param D n hn hc hY f _ _

theorem exp_add_argChange_eq_phase_of_hasPair {f : RelatedPairFamily Y R} {p q : ComplexTwoSpace} {d θ : ℝ} (h : f.HasPair p q d) (hθ : Circle.exp θ = phase p.1) :
    Circle.exp (θ + d) = phase q.1 := by
  obtain ⟨z, rfl, rfl, rfl⟩ := h
  rw [Circle.exp_add, f.phase_snd_eq_exp_mul, hθ, mul_comm]

theorem exp_sub_argChange_eq_phase_of_hasPair {f : RelatedPairFamily Y R} {p q : ComplexTwoSpace} {d θ : ℝ} (h : f.HasPair p q d) (hθ : Circle.exp θ = phase q.1) :
    Circle.exp (θ - d) = phase p.1 := by
  obtain ⟨z, rfl, rfl, rfl⟩ := h
  rw [Circle.exp_sub, hθ, f.phase_snd_eq_exp_mul]; simp

theorem exp_add_eq_phase_of_isArgChangePath {β : C(I, ComplexTwoSpace)} {Y' : Set ComplexTwoSpace} {p q : ComplexTwoSpace} {d θ : ℝ} (h : IsArgChangePath β Y' p q d)
    (hθ : Circle.exp θ = phase p.1) : Circle.exp (θ + d) = phase q.1 := by
  obtain ⟨-, h0, h1, θb, hθb, hd⟩ := h
  have := hθb 0
  rw [h0, ← hθ] at this
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp this
  rw [← h1, ← hθb 1, show θ + d = θb 1 + (-m : ℤ) * (2 * Real.pi) by push_cast; linarith,
    Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem jump_eq_twistedJump_mul_third_zpow (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (p q : ComplexTwoSpace) (d : ℝ) :
    D.jump p q = twistedJump D n p q d * D.tuple.third ^ (twoPiCrossings p d - extendByZero n p + extendByZero n q) := by
  rw [twistedJump, mul_assoc, ← zpow_add,
    show extendByZero n p - extendByZero n q - twoPiCrossings p d + (twoPiCrossings p d - extendByZero n p + extendByZero n q) = 0 by ring, zpow_zero, mul_one]

theorem jump_swap_eq_inv (D : StandardHolonomyWithJump Y R G) (p q : ComplexTwoSpace) : D.jump q p = (D.jump p q)⁻¹ := by
  simp [StandardHolonomyWithJump.jump]

theorem holonomy_eq_third_zpow_of_isArgChangePath (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n) {p q : ↥genericLocus} (γ : Path p q)
    {β : C(I, ComplexTwoSpace)} {Y' : Set ComplexTwoSpace} {d : ℝ} (hβ : ∀ t, (γ t).1 = β t) (hA : IsArgChangePath β Y' p q d) :
    D.holonomy.toFun γ = D.tuple.third ^ (twoPiCrossings p d - extendByZero n p + extendByZero n q) := by
  obtain ⟨-, h0, -, θ, hθ, hd⟩ := hA
  rw [hn γ θ (fun t => by rw [hβ t]; exact hθ t), angleTurns_eq,
    twoPiCrossings_eq_of_exp_eq_phase (θ := θ 0) (by rw [hθ 0, h0]) d, show θ 0 + d = θ 1 by linarith, extendByZero_coe, extendByZero_coe]

theorem jump_eq_zpow_of_hasPair (D : StandardHolonomyWithJump Y R G) (n : ↥genericLocus → ℤ) (hn : HolonomyEqPowTurns D n) (hc : ∀ a b : G, a * b = b * a)
    (hY : Y ⊆ genericLocus) (f : RelatedPairFamily Y R) {j : G} {U X : ℤ} (hU : j ^ U = twistedJumpOnFamily D n f) (hX : j ^ X = D.tuple.third)
    {p q : ComplexTwoSpace} {d : ℝ} (h : f.HasPair p q d) :
    D.jump p q = j ^ (U + X * (twoPiCrossings p d - extendByZero n p + extendByZero n q)) := by
  rw [jump_eq_twistedJump_mul_third_zpow D n p q d, twistedJump_eq_twistedJumpOnFamily_of_hasPair D n hn hc hY f h, ← hU, ← hX, ← zpow_mul, ← zpow_add]

theorem zpow_eq_zpow_iff_orderOf_dvd_sub {j : G} (a b : ℤ) : j ^ a = j ^ b ↔ (orderOf j : ℤ) ∣ b - a := by
  rw [zpow_eq_zpow_iff_modEq, Int.modEq_iff_dvd]

end TwistedJump
end FourManifoldQuotient
