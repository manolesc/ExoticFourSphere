import MonopoleEquations.ThinTubeGluing.DeckPeriodicTubeFieldEquations
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem centralElement_signs_mem_unitary (e₁ e₂ : ℝ) (h1 : IsSign e₁) (h2 : IsSign e₂) :
    centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)] ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun i => ?_), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;>
  fin_cases i <;> simp [centralElement]

theorem mem_ineffectiveKernel_iff (γ : GaugeAmbientAlgebra 2 2) : γ ∈ ineffectiveKernel ↔
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ γ = centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)] := by
  constructor
  · rintro ⟨hu, ha⟩
    exact (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel γ hu).1 ha
  · rintro ⟨e₁, e₂, h1, h2, rfl⟩
    exact ⟨centralElement_signs_mem_unitary e₁ e₂ h1 h2, (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel _ (centralElement_signs_mem_unitary e₁ e₂ h1 h2)).2 ⟨e₁, e₂, h1, h2, rfl⟩⟩

theorem star_centralElement_signs (e₁ e₂ : ℝ) : star (centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)]) = centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)] := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [centralElement]

theorem centralElement_signs_mul_self (e₁ e₂ : ℝ) (h1 : IsSign e₁) (h2 : IsSign e₂) :
    centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)] * centralElement ![e₁, e₂] ![(e₁ : ℂ), (e₁ : ℂ)] = 1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [centralElement]

theorem mul_comm_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : ∀ g, γ * g = g * γ := by
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_ineffectiveKernel_iff γ).1 h
  refine ((QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 2 2 _ (centralElement_signs_mem_unitary e₁ e₂ h1 h2)).1).2 ⟨![e₁, e₂], ![(e₁ : ℂ), (e₁ : ℂ)], ?_, ?_, rfl⟩
  · intro a; fin_cases a <;> simpa
  · intro b; fin_cases b <;> rcases h1 with rfl | rfl <;> simp

theorem adjointAction_eq_one_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : InfinitesimalGaugeAlgebra.adjointAction γ = 1 :=
  ((QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 2 2 γ h.1).2).2 (mul_comm_of_mem_ineffectiveKernel h)

theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra 2 2) = 1 :=
  ((QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 2 2 1 (Submonoid.one_mem _)).2).2 (fun g => by simp)

theorem norm_fst_apply_le_norm (x : GaugeAmbientAlgebra 2 2) (i : Fin 2) : ‖x.1 i‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.1 i).trans (norm_fst_le x)

theorem eq_of_isSign_of_norm_sub_lt_two {e e' : ℝ} (h : IsSign e) (h' : IsSign e') (hl : ‖(e : ℍ) - (e' : ℍ)‖ < 2) : e = e' := by
  rw [← Quaternion.coe_sub, Quaternion.norm_coe] at hl
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> first | rfl | (exfalso; norm_num at hl)

theorem eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) (hl : ‖γ - γ'‖ < 2) : γ = γ' := by
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_ineffectiveKernel_iff γ).1 h
  obtain ⟨e₁', e₂', h1', h2', rfl⟩ := (mem_ineffectiveKernel_iff γ').1 h'
  have a0 := (norm_fst_apply_le_norm _ 0).trans_lt hl
  have a1 := (norm_fst_apply_le_norm _ 1).trans_lt hl
  simp only [centralElement, Prod.fst_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1
  have := eq_of_isSign_of_norm_sub_lt_two h1 h1' a0
  have := eq_of_isSign_of_norm_sub_lt_two h2 h2' a1
  subst e₁' e₂'
  rfl

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  ext v m
  simp only [leftRightMulCLM, piLpCLM_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, piLpProj_apply, smul_eq_mul, one_apply_eq_self]
  fin_cases m <;> simp [Fin.sum_univ_four, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionMk]

theorem mul_mem_ineffectiveKernel {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) : γ * γ' ∈ ineffectiveKernel :=
  ⟨Submonoid.mul_mem _ h.1 h'.1, by rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul, h.2, h'.2, one_mul]⟩

theorem positiveAction_eq_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : bifundamentalDoubletFirstRep.positiveAction ((1, 1, γ) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) := by
  simp only [QuaternionicRepresentation.positiveAction, Prod.fst_one, Prod.snd_one, h.2, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]

theorem negativeAction_eq_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : bifundamentalDoubletFirstRep.negativeAction ((1, 1, γ) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.negativeAction (1 : SpinGaugeMonoid 2 2) := by
  simp only [QuaternionicRepresentation.negativeAction, Prod.fst_one, Prod.snd_one, h.2, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]

theorem fieldSymmetryAction_eq_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : fieldSymmetryAction ((1, 1, γ) : SpinGaugeMonoid 2 2) = fieldSymmetryAction 1 := by
  simp only [fieldSymmetryAction, positiveAction_eq_of_mem_ineffectiveKernel h, adjointAction_eq_one_of_mem_ineffectiveKernel h, adjointAction_one, Prod.fst_one, Prod.snd_one]

theorem equationSymmetryAction_eq_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : equationSymmetryAction ((1, 1, γ) : SpinGaugeMonoid 2 2) = equationSymmetryAction 1 := by
  simp only [equationSymmetryAction, negativeAction_eq_of_mem_ineffectiveKernel h, adjointAction_eq_one_of_mem_ineffectiveKernel h, adjointAction_one, Prod.fst_one, Prod.snd_one]

theorem isIneffectiveCentral_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : bifundamentalDoubletFirstRep.IsIneffectiveCentral ((1, 1, γ) : SpinGaugeMonoid 2 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hu := Unitary.mem_iff.1 h.1
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩ <;> simp [Prod.ext_iff, hu.1, hu.2]
  · intro k
    ext1
    · simp
    · ext1
      · simp
      · exact mul_comm_of_mem_ineffectiveKernel h k.2.2
  · exact leftRightMulCLM_one_one
  · rw [positiveAction_eq_of_mem_ineffectiveKernel h]; simp [QuaternionicRepresentation.positiveAction, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]
  · rw [negativeAction_eq_of_mem_ineffectiveKernel h]; simp [QuaternionicRepresentation.negativeAction, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]

theorem ineffectiveKernel_properties [Fact FrameChangeActionProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧
    bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧ (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y := by
  have hA : FrameChangeActionProperties := Fact.out
  refine ⟨?_, ⟨Submonoid.one_mem _, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one⟩, fun γ h => ⟨?_, mul_comm_of_mem_ineffectiveKernel h, adjointAction_eq_one_of_mem_ineffectiveKernel h, ?_,
    fun γ' h' => ⟨mul_mem_ineffectiveKernel h h', eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two h h'⟩, isIneffectiveCentral_of_mem_ineffectiveKernel h, fun v => ?_, fun y => ?_⟩⟩
  · have hs : ({1, -1} : Set ℝ).Finite := (Set.finite_singleton _).insert _
    refine ((hs.prod hs).image fun p : ℝ × ℝ => centralElement ![p.1, p.2] ![(p.1 : ℂ), (p.1 : ℂ)]).subset ?_
    intro γ h
    obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_ineffectiveKernel_iff γ).1 h
    refine ⟨(e₁, e₂), ⟨?_, ?_⟩, rfl⟩
    · rcases h1 with rfl | rfl <;> simp
    · rcases h2 with rfl | rfl <;> simp
  · obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_ineffectiveKernel_iff γ).1 h
    rw [star_centralElement_signs]; exact h
  · obtain ⟨e₁, e₂, h1, h2, rfl⟩ := (mem_ineffectiveKernel_iff γ).1 h
    exact centralElement_signs_mul_self e₁ e₂ h1 h2
  · rw [fieldSymmetryAction_eq_of_mem_ineffectiveKernel h]; exact hA.2.1 v
  · rw [equationSymmetryAction_eq_of_mem_ineffectiveKernel h]; exact hA.2.2.1 y

end ModelTubeGeometry
end MonopoleEquations
