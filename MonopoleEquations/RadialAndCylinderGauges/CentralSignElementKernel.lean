import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CentralSignElements
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

abbrev centralSignElement (e₁ e₂ : ℝ) : GaugeAmbientAlgebra 2 2 := centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)]

theorem centralElement_mul_comm (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) (g : GaugeAmbientAlgebra 2 2) : centralElement e z * g = g * centralElement e z := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · exact Quaternion.coe_commutes (e a) (g.1 a)
  · exact mul_comm (z b) (g.2 b)

theorem star_centralElement (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) (hz : ∀ b, z b = 1 ∨ z b = -1) :
    star (centralElement e z) = centralElement e z := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp [centralElement]
  · rcases hz b with h | h <;> simp [centralElement, h]

theorem centralElement_mul_self (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) (he : ∀ a, IsSign (e a)) (hz : ∀ b, z b = 1 ∨ z b = -1) :
    centralElement e z * centralElement e z = 1 := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · rcases he a with h | h <;> simp [centralElement, h]
  · rcases hz b with h | h <;> simp [centralElement, h]

theorem centralElement_mem_unitary (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) (he : ∀ a, IsSign (e a)) (hz : ∀ b, z b = 1 ∨ z b = -1) :
    centralElement e z ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff, star_centralElement e z hz, centralElement_mul_self e z he hz]
  exact ⟨rfl, rfl⟩

theorem forall_isSign_and_forall_eq_one_or_neg_one {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) :
    (∀ a, IsSign (![e₁, e₂] a)) ∧ ∀ b, (![(e₁ : ℂ), (e₁ : ℂ)] b = 1 ∨ ![(e₁ : ℂ), (e₁ : ℂ)] b = -1) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simpa
  · fin_cases b <;> rcases h1 with h | h <;> simp [h]

theorem centralSignElement_mem_unitary {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) : centralSignElement e₁ e₂ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  centralElement_mem_unitary _ _ (forall_isSign_and_forall_eq_one_or_neg_one h1 h2).1 (forall_isSign_and_forall_eq_one_or_neg_one h1 h2).2

theorem mem_actionKernel_iff (g : GaugeAmbientAlgebra 2 2) : g ∈ actionKernel ↔ ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralSignElement e₁ e₂ := by
  constructor
  · rintro ⟨hu, ha⟩
    exact (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel g hu).1 ha
  · rintro ⟨e₁, e₂, h1, h2, rfl⟩
    exact ⟨centralSignElement_mem_unitary h1 h2, (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel _ (centralSignElement_mem_unitary h1 h2)).2 ⟨e₁, e₂, h1, h2, rfl⟩⟩

theorem actionKernel_finite : actionKernel.Finite := by
  have hS : (({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ)).Finite := (Set.toFinite _).prod (Set.toFinite _)
  refine (hS.image fun p => centralSignElement p.1 p.2).subset ?_
  intro g hg
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_actionKernel_iff g).1 hg
  exact ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩

theorem norm_centralSignElement_sub_apply_zero (a b a' b' : ℝ) : ‖(centralSignElement a b - centralSignElement a' b').1 0‖ = |a - a'| := by
  show ‖((a : ℍ) - (a' : ℍ))‖ = _
  rw [← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs]

theorem norm_centralSignElement_sub_apply_one (a b a' b' : ℝ) : ‖(centralSignElement a b - centralSignElement a' b').1 1‖ = |b - b'| := by
  show ‖((b : ℍ) - (b' : ℍ))‖ = _
  rw [← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs]

theorem eq_of_isSign_of_abs_sub_lt_two {a a' : ℝ} (h : IsSign a) (h' : IsSign a') (hl : |a - a'| < 2) : a = a' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | rfl | (exfalso; norm_num at hl)

theorem centralSignElement_eq_of_norm_sub_lt_two {a b a' b' : ℝ} (ha : IsSign a) (hb : IsSign b) (ha' : IsSign a') (hb' : IsSign b')
    (h : ‖centralSignElement a b - centralSignElement a' b'‖ < 2) : centralSignElement a b = centralSignElement a' b' := by
  have h0 : |a - a'| < 2 := by
    rw [← norm_centralSignElement_sub_apply_zero a b a' b']; exact lt_of_le_of_lt ((norm_le_pi_norm _ 0).trans (norm_fst_le _)) h
  have h1 : |b - b'| < 2 := by
    rw [← norm_centralSignElement_sub_apply_one a b a' b']; exact lt_of_le_of_lt ((norm_le_pi_norm _ 1).trans (norm_fst_le _)) h
  rw [eq_of_isSign_of_abs_sub_lt_two ha ha' h0, eq_of_isSign_of_abs_sub_lt_two hb hb' h1]

end CentralSignElements
end MonopoleEquations
