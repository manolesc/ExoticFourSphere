import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.InfiniteCyclicCover

noncomputable section

open Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

def mappingTorusGeneratingRel (a b : F × ℝ) : Prop := b = (φ a.1, a.2 - 1)

def GeneratingRelationQuot : Type _ := Quot (mappingTorusGeneratingRel φ)

instance instTopologicalSpaceMappingTorusQuot : TopologicalSpace (GeneratingRelationQuot φ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

lemma mappingTorusRel_iff (a b : F × ℝ) : mappingTorusGeneratingRel φ a b ↔ toCover φ b = (-1 : ℤ) +ᵥ toCover φ a := by
  rw [mappingTorusGeneratingRel, neg_one_vadd_toCover]; rfl

def quotToMappingTorus : GeneratingRelationQuot φ → TwistedProductQuotient φ :=
  Quot.lift (fun p => TwistedProductQuotient.mk φ (toCover φ p)) (by
    intro a b h
    exact ((TwistedProductQuotient.mk_eq_mk_iff φ).mpr ⟨-1, ((mappingTorusRel_iff φ a b).mp h).symm⟩).symm)

lemma continuous_quotToMappingTorus : Continuous (quotToMappingTorus φ) :=
  continuous_quot_lift _ (TwistedProductQuotient.continuous_mk φ)

lemma quot_mk_vadd (n : ℤ) (p : ProductCoveringSpace φ) :
    (Quot.mk (mappingTorusGeneratingRel φ) ((n +ᵥ p : ProductCoveringSpace φ) : F × ℝ) : GeneratingRelationQuot φ) =
      Quot.mk (mappingTorusGeneratingRel φ) (p : F × ℝ) := by
  have hstep : ∀ q : ProductCoveringSpace φ, (Quot.mk (mappingTorusGeneratingRel φ) (((-1 : ℤ) +ᵥ q : ProductCoveringSpace φ) : F × ℝ)
      : GeneratingRelationQuot φ) = Quot.mk _ (q : F × ℝ) :=
    fun q => (Quot.sound ((mappingTorusRel_iff φ q _).mpr rfl)).symm
  have hstep' : ∀ q : ProductCoveringSpace φ, (Quot.mk (mappingTorusGeneratingRel φ) (((1 : ℤ) +ᵥ q : ProductCoveringSpace φ) : F × ℝ)
      : GeneratingRelationQuot φ) = Quot.mk _ (q : F × ℝ) := fun q => by
    have := hstep ((1 : ℤ) +ᵥ q)
    rw [← add_vadd, show (-1 : ℤ) + 1 = 0 from by norm_num, zero_vadd] at this
    exact this.symm
  induction n using Int.induction_on generalizing p with
  | zero => rw [zero_vadd]
  | succ n ih => rw [add_comm, add_vadd, hstep']; exact ih p
  | pred n ih => rw [sub_eq_add_neg, add_comm, add_vadd, hstep]; exact ih p

def mappingTorusToQuot : TwistedProductQuotient φ → GeneratingRelationQuot φ :=
  Quotient.lift (fun p : ProductCoveringSpace φ => Quot.mk (mappingTorusGeneratingRel φ) (p : F × ℝ)) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    exact quot_mk_vadd φ n b)

lemma continuous_mappingTorusToQuot : Continuous (mappingTorusToQuot φ) :=
  continuous_quot_lift _ continuous_quot_mk

def TwistedProductQuotient.quotHomeomorph : GeneratingRelationQuot φ ≃ₜ TwistedProductQuotient φ where
  toFun := quotToMappingTorus φ
  invFun := mappingTorusToQuot φ
  left_inv := by rintro ⟨p⟩; rfl
  right_inv := by rintro ⟨p⟩; rfl
  continuous_toFun := continuous_quotToMappingTorus φ
  continuous_invFun := continuous_mappingTorusToQuot φ

@[simp] lemma TwistedProductQuotient.quotHomeomorph_mk (p : F × ℝ) :
    TwistedProductQuotient.quotHomeomorph φ (Quot.mk _ p) = TwistedProductQuotient.mk φ (toCover φ p) := rfl

@[simp] lemma TwistedProductQuotient.quotHomeomorph_symm_mk (p : ProductCoveringSpace φ) :
    (TwistedProductQuotient.quotHomeomorph φ).symm (TwistedProductQuotient.mk φ p) = Quot.mk _ (p : F × ℝ) := rfl

end ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace
