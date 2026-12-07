import FourManifoldQuotient.CellHolonomy.ConjugationRelationClosure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open Subgroup

namespace FaceGroupPresentation
universe uu
variable {G : Type uu} [Group G]

def twistFourFive (x1 x2 x3 : G) : G := (x1 * x2 * x3)⁻¹
def twistThreeFour (a x1 x2 : G) : G := x1 * x2 * a
def twistOneFour (b x2 x3 : G) : G := x2 * x3 * b
def twistTwoFour (a b x1 x2 : G) : G := b⁻¹ * x1 * (twistThreeFour a x1 x2)⁻¹
def twistOneThreeInFaceFourFive (a b x1 x2 x3 : G) : G := a⁻¹ * twistFourFive x1 x2 x3 * b⁻¹
def twistOneThreeInFaceTwoFive (a b x1 x2 x3 : G) : G := x2 * (twistOneFour b x2 x3)⁻¹ * (twistThreeFour a x1 x2)⁻¹
def vertexSubgroup (a b x1 x2 x3 : G) : Subgroup G := closure {a, b, x1, x2, x3}
def faceSubgroupOneFive (a b x1 x2 : G) : Subgroup G := closure {x1, b, twistThreeFour a x1 x2}
def faceSubgroupFourFive (a b x1 x2 x3 : G) : Subgroup G := closure {twistFourFive x1 x2 x3, a, b}
def faceSubgroupTwoFive (a b x1 x2 x3 : G) : Subgroup G := closure {x2, twistThreeFour a x1 x2, twistOneFour b x2 x3}
def faceSubgroupThreeFive (a b x2 x3 : G) : Subgroup G := closure {x3, a, twistOneFour b x2 x3}

structure PresentationHypotheses (a b x1 x2 x3 s t j j' z g1 g2 g₄ g5 g6 g7 g8 g9 g11 g12 g13 g14 g15 g16 : G) : Prop where
  conj_a_x1_eq : a * x1 * a⁻¹ = x2⁻¹ * x1 * x2
  a_conj_x2 : a * x2 * a⁻¹ = x2⁻¹ * x1⁻¹ * x2 * x1 * x2
  conj_a_x3_eq : a * x3 * a⁻¹ = x3
  conj_b_x1_eq : b * x1 * b⁻¹ = x1
  conj_b_x2_eq : b * x2 * b⁻¹ = x3⁻¹ * x2 * x3
  conj_b_x3_eq : b * x3 * b⁻¹ = x3⁻¹ * x2⁻¹ * x3 * x2 * x3
  a_mul_twist_eq_one : a * twistThreeFour a x1 x2 = 1
  g1_mem_vertexGroup : g1 ∈ vertexSubgroup a b x1 x2 x3
  g2_mem_vertexGroup : g2 ∈ vertexSubgroup a b x1 x2 x3
  fourthGenerator_mem_vertexGroup : g₄ ∈ vertexSubgroup a b x1 x2 x3
  g5_mem_vertexGroup : g5 ∈ vertexSubgroup a b x1 x2 x3
  g6_mem_vertexGroup : g6 ∈ vertexSubgroup a b x1 x2 x3
  g7_mem_vertexGroup : g7 ∈ vertexSubgroup a b x1 x2 x3
  g8_mem_vertexGroup : g8 ∈ vertexSubgroup a b x1 x2 x3
  g9_mem_vertexGroup : g9 ∈ vertexSubgroup a b x1 x2 x3
  g11_mem_vertexGroup : g11 ∈ vertexSubgroup a b x1 x2 x3
  g12_mem_vertexGroup : g12 ∈ vertexSubgroup a b x1 x2 x3
  g13_mem_vertexGroup : g13 ∈ vertexSubgroup a b x1 x2 x3
  g14_mem_vertexGroup : g14 ∈ vertexSubgroup a b x1 x2 x3
  g15_mem_vertexGroup : g15 ∈ vertexSubgroup a b x1 x2 x3
  g16_mem_vertexGroup : g16 ∈ vertexSubgroup a b x1 x2 x3
  isConjBy_s_conj_twist : IsConjBy (vertexSubgroup a b x1 x2 x3) (s⁻¹ * twistOneFour b x2 x3 * s) (twistTwoFour a b x1 x2)
  isConjBy_s_conj_x2 : IsConjBy (vertexSubgroup a b x1 x2 x3) (s⁻¹ * x2 * s) x3⁻¹
  isConjBy_s_conj_x3_mul_twist_inv_sq : IsConjBy (vertexSubgroup a b x1 x2 x3) (s⁻¹ * (x3 * (twistOneFour b x2 x3)⁻¹ * (twistOneFour b x2 x3)⁻¹) * s) x1⁻¹
  mem_iff_t_conj_mem : ∀ y, y ∈ faceSubgroupOneFive a b x1 x2 ↔ t⁻¹ * y * t ∈ faceSubgroupFourFive a b x1 x2 x3
  isConjBy_t_conj_x1 : IsConjBy (vertexSubgroup a b x1 x2 x3) (t⁻¹ * x1 * t) (twistFourFive x1 x2 x3)⁻¹
  isConjBy_t_conj_b : IsConjBy (vertexSubgroup a b x1 x2 x3) (t⁻¹ * b * t) b
  isConjBy_t_conj_twist_mul_x1_inv : IsConjBy (vertexSubgroup a b x1 x2 x3) (t⁻¹ * (twistThreeFour a x1 x2 * x1⁻¹) * t) (twistOneThreeInFaceFourFive a b x1 x2 x3)
  mem_iff_j_conj_mem : ∀ y, y ∈ faceSubgroupTwoFive a b x1 x2 x3 ↔ j⁻¹ * y * j ∈ faceSubgroupTwoFive a b x1 x2 x3
  j_sq_eq_x2_or_inv : j * j = x2 ∨ j * j = x2⁻¹
  isConjBy_j_conj_twist : IsConjBy (faceSubgroupTwoFive a b x1 x2 x3) (j⁻¹ * twistThreeFour a x1 x2 * j) ((twistOneThreeInFaceTwoFive a b x1 x2 x3)⁻¹ * x2)
  isConjBy_j_conj_faceTwist : IsConjBy (vertexSubgroup a b x1 x2 x3) (j⁻¹ * twistOneThreeInFaceTwoFive a b x1 x2 x3 * j) ((twistThreeFour a x1 x2)⁻¹ * x2)
  mem_iff_jPrime_conj_mem : ∀ y, y ∈ faceSubgroupThreeFive a b x2 x3 ↔ j'⁻¹ * y * j' ∈ faceSubgroupThreeFive a b x2 x3
  isConjBy_jPrime_conj_x3 : IsConjBy (vertexSubgroup a b x1 x2 x3) (j'⁻¹ * x3 * j') x3
  isConjBy_jPrime_conj_a_inv : IsConjBy (faceSubgroupThreeFive a b x2 x3) (j'⁻¹ * a⁻¹ * j') (twistOneFour b x2 x3 * x3⁻¹)
  isConjBy_jPrime_conj_twist_inv : IsConjBy (vertexSubgroup a b x1 x2 x3) (j'⁻¹ * (twistOneFour b x2 x3)⁻¹ * j') (a * x3⁻¹)
  jPrime_eq_conj_j : j' = g1 * s⁻¹ * g2 * j * g2⁻¹ * s * g1⁻¹
  t_eq_mul_jPrime_or_inv : t = g₄ * s⁻¹ * g5 * j' * g6 ∨ t = g₄ * s⁻¹ * g5 * j'⁻¹ * g6
  z_eq_mul_j_or_inv : z = g7 * j * g8 * t * g9 ∨ z = g7 * j⁻¹ * g8 * t * g9
  z_mul_conj_mul_z_eq : z * (g16 * s⁻¹ * g15 * s * g16⁻¹) * z = g11 * s⁻¹ * g12 * t * g13 * s * g14
  closure_generators_eq_top : closure ({a, b, x1, x2, x3, s, t, j, z} : Set G) = ⊤

theorem forall_mem_zpowers_of_presentationHypotheses {a b x1 x2 x3 s t j j' z g1 g2 g₄ g5 g6 g7 g8 g9 g11 g12 g13 g14 g15 g16 : G}
    (h : PresentationHypotheses a b x1 x2 x3 s t j j' z g1 g2 g₄ g5 g6 g7 g8 g9 g11 g12 g13 g14 g15 g16) :
    (∀ y : G, y ∈ zpowers j) ∧ a = x1⁻¹ ∧ b = 1 ∧ x2 = x1 ∧ x3 = x1⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := forall_mem_zpowers_of_conj_relations a b x1 x2 x3 s t j j' z g1 g2 g₄ g5 g6 g7 g8 g9 g11 g12 g13 g14 g15 g16
    (twistFourFive x1 x2 x3) (twistThreeFour a x1 x2) (twistOneFour b x2 x3) (twistTwoFour a b x1 x2) (twistOneThreeInFaceFourFive a b x1 x2 x3) (twistOneThreeInFaceTwoFive a b x1 x2 x3) (vertexSubgroup a b x1 x2 x3)
    h.conj_a_x1_eq h.conj_a_x3_eq h.conj_b_x1_eq h.conj_b_x2_eq h.conj_b_x3_eq rfl rfl rfl rfl rfl rfl rfl h.a_mul_twist_eq_one h.g1_mem_vertexGroup h.g2_mem_vertexGroup h.fourthGenerator_mem_vertexGroup h.g5_mem_vertexGroup h.g6_mem_vertexGroup h.g7_mem_vertexGroup h.g8_mem_vertexGroup h.g9_mem_vertexGroup
    h.g11_mem_vertexGroup h.g12_mem_vertexGroup h.g13_mem_vertexGroup h.g14_mem_vertexGroup h.g15_mem_vertexGroup h.g16_mem_vertexGroup h.isConjBy_s_conj_twist h.isConjBy_s_conj_x2 h.isConjBy_s_conj_x3_mul_twist_inv_sq h.mem_iff_t_conj_mem h.isConjBy_t_conj_x1 h.isConjBy_t_conj_b h.isConjBy_t_conj_twist_mul_x1_inv h.mem_iff_j_conj_mem h.j_sq_eq_x2_or_inv h.isConjBy_j_conj_twist h.isConjBy_j_conj_faceTwist
    h.mem_iff_jPrime_conj_mem h.isConjBy_jPrime_conj_x3 h.isConjBy_jPrime_conj_a_inv h.isConjBy_jPrime_conj_twist_inv h.jPrime_eq_conj_j h.t_eq_mul_jPrime_or_inv h.z_eq_mul_j_or_inv h.z_mul_conj_mul_z_eq h.closure_generators_eq_top
  obtain ⟨u, hu⟩ : ∃ u, twistThreeFour a x1 x2 = u := ⟨_, rfl⟩
  rw [hu] at h1 h3 h4 h5
  exact ⟨h0, by rw [h1, h3], h2, by rw [h4, h3], by rw [h5, h3]⟩

theorem exists_presentationHypotheses_int : ∃ j : Multiplicative ℤ,
    PresentationHypotheses (j * j)⁻¹ 1 (j * j) (j * j) (j * j)⁻¹ j 1 j j j 1 1 1 1 1 1 1 1 (j * j) 1 1 1 1 1 := by
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Multiplicative ℤ, Multiplicative.ofAdd 1 = j := ⟨_, rfl⟩
  rw [hj]
  have sim : ∀ (A : Subgroup (Multiplicative ℤ)) x y, x = y → IsConjBy A x y := fun A x y h => ⟨1, one_mem _, by simp [h]⟩
  have triv : ∀ (A : Subgroup (Multiplicative ℤ)) y, y ∈ A ↔ j⁻¹ * y * j ∈ A := by
    intro A y; rw [mul_comm j⁻¹ y]; simp
  refine ⟨by group, by group, by group, by group, by simp [mul_assoc], by group, by unfold twistThreeFour; group, one_mem _, one_mem _, one_mem _, one_mem _,
    one_mem _, one_mem _, one_mem _, one_mem _, subset_closure (by simp), one_mem _, one_mem _, one_mem _, one_mem _, one_mem _,
    sim _ _ _ (by unfold twistTwoFour twistOneFour twistThreeFour; group), sim _ _ _ (by simp [mul_assoc]), sim _ _ _ (by unfold twistOneFour; group), ?_,
    sim _ _ _ (by simp [twistFourFive, mul_assoc]), sim _ _ _ (by group), sim _ _ _ (by unfold twistOneThreeInFaceFourFive twistThreeFour twistFourFive; group), triv _, Or.inl rfl,
    sim _ _ _ (by unfold twistOneThreeInFaceTwoFive twistThreeFour twistOneFour; group), sim _ _ _ (by unfold twistOneThreeInFaceTwoFive twistThreeFour twistOneFour; group), triv _, sim _ _ _ (by group),
    sim _ _ _ (by unfold twistOneFour; group), sim _ _ _ (by unfold twistOneFour; group), by group, Or.inl (by group), Or.inl (by group), by group, ?_⟩
  · intro y
    have e : faceSubgroupOneFive (j * j)⁻¹ 1 (j * j) (j * j) = faceSubgroupFourFive (j * j)⁻¹ 1 (j * j) (j * j) (j * j)⁻¹ := by
      have e1 : twistThreeFour (j * j)⁻¹ (j * j) (j * j) = j * j := by simp [twistThreeFour, mul_assoc]
      have e2 : twistFourFive (j * j) (j * j) (j * j)⁻¹ = (j * j)⁻¹ := by unfold twistFourFive; group
      unfold faceSubgroupOneFive faceSubgroupFourFive
      rw [e1, e2]
      apply le_antisymm
      · have := inv_mem (mem_closure_triple (j * j)⁻¹ (j * j)⁻¹ 1).1
        rw [inv_inv] at this
        exact closure_triple_le this (one_mem _) this
      · have := inv_mem (mem_closure_triple (j * j) 1 (j * j)).1
        exact closure_triple_le this this (one_mem _)
    rw [e]; simp
  · rw [eq_top_iff]
    intro y _
    have : y = j ^ (Multiplicative.toAdd y) := by rw [← hj]; simp [← ofAdd_zsmul]
    rw [this]
    exact zpow_mem (subset_closure (by simp)) _

end FaceGroupPresentation
