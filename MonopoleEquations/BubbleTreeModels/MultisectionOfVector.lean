import MonopoleEquations.BubbleTreeModels.BumpFunctionUnitaryGroup
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultisectionSpan

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orbitTube (R : OrthogonalRep r E) (S : Set E) : Set E := {e | ∃ g ∈ unitary (StandardInnerSpaceEnd r), ∃ x ∈ S, e = R.toFun g x}

open Classical in
def multisectionOfVector (R : OrthogonalRep r E) (e₀ : E) (Γ : Finset (StandardInnerSpaceEnd r)) (S : Set E) (c : ℝ) (w : StandardInnerSpace r) (e : E) :
    Multiset (StandardInnerSpace r) :=
  if h : ∃ g ∈ unitary (StandardInnerSpaceEnd r), ∃ x ∈ S, e = R.toFun g x then
    Γ.val.map fun γ => smoothBumpBelowSq c (‖h.choose_spec.2.choose - e₀‖ ^ 2) • h.choose (γ w)
  else Γ.val.map fun _ => 0

variable {R : OrthogonalRep r E} {e₀ : E} {Γ : Finset (StandardInnerSpaceEnd r)} {S : Set E}

section
variable (hΓ : ∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀)
  (hS : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ S, R.toFun g e ∈ S ↔ g ∈ Γ)
include hΓ hS

lemma map_smul_apply_eq_of_orthogonalRep_eq {g g' : StandardInnerSpaceEnd r} {x x' : E} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (hg' : g' ∈ unitary (StandardInnerSpaceEnd r))
    (hx : x ∈ S) (hx' : x' ∈ S) (h : R.toFun g x = R.toFun g' x') (c : ℝ) (w : StandardInnerSpace r) :
    Γ.val.map (fun γ => smoothBumpBelowSq c (‖x - e₀‖ ^ 2) • g (γ w)) =
      Γ.val.map (fun γ => smoothBumpBelowSq c (‖x' - e₀‖ ^ 2) • g' (γ w)) := by
  set h0 := star g' * g with hh0def
  have hu : h0 ∈ unitary (StandardInnerSpaceEnd r) := Submonoid.mul_mem _ (Unitary.star_mem hg') hg
  have hxx : R.toFun h0 x = x' := by
    rw [hh0def, R.map_mul, ContinuousLinearMap.mul_apply, h, orthogonalRep_star_apply_apply R hg']
  have hh0 : h0 ∈ Γ := (hS h0 hu x hx).1 (hxx ▸ hx')
  have hnorm : ‖x' - e₀‖ = ‖x - e₀‖ := by
    rw [← hxx, ← ((hΓ h0).1 hh0).2, ← map_sub, R.norm_map_of_mem_unitary h0 hu]
    rw [((hΓ h0).1 hh0).2]
  have hg0 : g = g' * h0 := by
    rw [hh0def, ← mul_assoc, Unitary.mul_star_self_of_mem hg', one_mul]
  conv_rhs => rw [← map_mul_left_eq_self hΓ hh0, Multiset.map_map]
  refine Multiset.map_congr rfl fun γ _ => ?_
  simp only [Function.comp_apply, hnorm, hg0, ContinuousLinearMap.mul_apply]

lemma multisectionOfVector_orthogonalRep_apply (c : ℝ) (w : StandardInnerSpace r) {g : StandardInnerSpaceEnd r} {x : E} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (hx : x ∈ S) :
    multisectionOfVector R e₀ Γ S c w (R.toFun g x) = Γ.val.map (fun γ => smoothBumpBelowSq c (‖x - e₀‖ ^ 2) • g (γ w)) := by
  have h : ∃ g' ∈ unitary (StandardInnerSpaceEnd r), ∃ x' ∈ S, R.toFun g x = R.toFun g' x' := ⟨g, hg, x, hx, rfl⟩
  rw [multisectionOfVector, dif_pos h]
  exact (map_smul_apply_eq_of_orthogonalRep_eq hΓ hS hg h.choose_spec.1 hx h.choose_spec.2.choose_spec.1
    h.choose_spec.2.choose_spec.2 c w).symm

end

lemma multisectionOfVector_eq_zero_of_not_mem_orbitTube (c : ℝ) (w : StandardInnerSpace r) {e : E} (he : e ∉ orbitTube R S) :
    multisectionOfVector R e₀ Γ S c w e = Γ.val.map (fun _ => 0) := by
  rw [multisectionOfVector, dif_neg (show ¬ ∃ g ∈ unitary (StandardInnerSpaceEnd r), ∃ x ∈ S, e = R.toFun g x from he)]

lemma norm_le_one_of_mem_multisectionOfVector (c : ℝ) (w : StandardInnerSpace r) (hw : ‖w‖ ≤ 1) (hU : ∀ γ ∈ Γ, γ ∈ unitary (StandardInnerSpaceEnd r)) (e : E) :
    ∀ v ∈ multisectionOfVector R e₀ Γ S c w e, ‖v‖ ≤ 1 := by
  intro v hv
  rw [multisectionOfVector] at hv
  split_ifs at hv with h
  · obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (smoothBumpBelowSq_nonneg _ _),
      ContinuousLinearMap.norm_map_of_mem_unitary h.choose_spec.1,
      ContinuousLinearMap.norm_map_of_mem_unitary (hU γ hγ)]
    nlinarith [smoothBumpBelowSq_le_one c (‖h.choose_spec.2.choose - e₀‖ ^ 2), smoothBumpBelowSq_nonneg c (‖h.choose_spec.2.choose - e₀‖ ^ 2), norm_nonneg w]
  · obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hv
    simp

lemma multisectionOfVector_equivariant (hΓ : ∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀)
    (hS : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ S, R.toFun g e ∈ S ↔ g ∈ Γ) (c : ℝ) (w : StandardInnerSpace r) :
    ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e, multisectionOfVector R e₀ Γ S c w (R.toFun g e) = (multisectionOfVector R e₀ Γ S c w e).map g := by
  intro g hg e
  by_cases he : e ∈ orbitTube R S
  · obtain ⟨g₁, hg₁, x, hx, rfl⟩ := he
    rw [← ContinuousLinearMap.mul_apply, ← R.map_mul, multisectionOfVector_orthogonalRep_apply hΓ hS c w (Submonoid.mul_mem _ hg hg₁) hx,
      multisectionOfVector_orthogonalRep_apply hΓ hS c w hg₁ hx, Multiset.map_map]
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp [map_smul]
  · have he' : R.toFun g e ∉ orbitTube R S := by
      rintro ⟨g₁, hg₁, x, hx, hgx⟩
      apply he
      refine ⟨star g * g₁, Submonoid.mul_mem _ (Unitary.star_mem hg) hg₁, x, hx, ?_⟩
      rw [R.map_mul, ContinuousLinearMap.mul_apply, ← hgx, orthogonalRep_star_apply_apply R hg]
    rw [multisectionOfVector_eq_zero_of_not_mem_orbitTube c w he, multisectionOfVector_eq_zero_of_not_mem_orbitTube c w he', Multiset.map_map]
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp

end EquivariantMultisectionSpan
end MonopoleEquations
