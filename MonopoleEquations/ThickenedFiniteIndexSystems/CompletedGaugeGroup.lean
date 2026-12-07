import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedGaugeGroupConstruction
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [Fact ContinuousExtensionProperties]

theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j l : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).2.1 Q h u v
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)

def completedMul : 𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2) :=
  𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul
def completedStar : 𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2) := 𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star
def gaugeGroupClosure : Set (𝒮.algebraScale.CompletedLevel (k + 2)) := closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)
abbrev CompletedGaugeGroup : Type := {a : 𝒮.algebraScale.CompletedLevel (k + 2) // a ∈ gaugeGroupClosure 𝒮 k}

variable [Fact ContinuousExtensionProperties] [hV : Fact 𝒮.IsAdmissible] [hk : Fact (7 ≤ k)]

theorem isBoundedBilinear_mul : 𝒮.algebraScale.IsBoundedBilinear 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul :=
  (hV.out.mul_isTameBilinear (k + 2) (k + 2) (by have := hk.out; omega) le_rfl).1

theorem completedMul_toCompletedLevel (g h : SA) : completedMul 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.algebraScale.toCompletedLevel (k + 2) h) = 𝒮.algebraScale.toCompletedLevel (k + 2) (𝒮.mul g h) :=
  bilinearExtension_toCompletedLevel _ _ _ _ _ _ _ (isBoundedBilinear_mul 𝒮 k) g h

theorem completedStar_toCompletedLevel (g : SA) : completedStar 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) g) = 𝒮.algebraScale.toCompletedLevel (k + 2) (𝒮.star g) :=
  continuousExtension_toCompletedLevel _ _ _ _ _ (hV.out.star_isBoundedLinear (k + 2)) g

theorem completedMul_assoc (a b c : 𝒮.algebraScale.CompletedLevel (k + 2)) : completedMul 𝒮 k (completedMul 𝒮 k a b) c = completedMul 𝒮 k a (completedMul 𝒮 k b c) := by
  refine (denseRange_toCompletedLevel 𝒮.algebraScale (k + 2)).induction_on₃ (p := fun a b c => completedMul 𝒮 k (completedMul 𝒮 k a b) c = completedMul 𝒮 k a (completedMul 𝒮 k b c))
    (isClosed_eq ?_ ?_) ?_ a b c
  · fun_prop
  · fun_prop
  · intro g h l
    simp only [completedMul_toCompletedLevel, hV.out.mul_assoc]

theorem toCompletedLevel_one_completedMul (a : 𝒮.algebraScale.CompletedLevel (k + 2)) : completedMul 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) a = a := by
  refine (denseRange_toCompletedLevel 𝒮.algebraScale (k + 2)).induction_on (p := fun a => completedMul 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) a = a) a
    (isClosed_eq ?_ ?_) ?_
  · fun_prop
  · fun_prop
  · intro g
    simp only [completedMul_toCompletedLevel, (hV.out.one_mul_and_mul_one g).1]

theorem toCompletedLevel_one_mem_gaugeGroupClosure : 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one ∈ gaugeGroupClosure 𝒮 k := subset_closure ⟨_, hV.out.one_mem, rfl⟩

theorem completedMul_mem_gaugeGroupClosure {a b : 𝒮.algebraScale.CompletedLevel (k + 2)} (ha : a ∈ gaugeGroupClosure 𝒮 k) (hb : b ∈ gaugeGroupClosure 𝒮 k) : completedMul 𝒮 k a b ∈ gaugeGroupClosure 𝒮 k := by
  refine map_mem_closure₂ (f := fun a b => completedMul 𝒮 k a b) (by fun_prop) ha hb ?_
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  exact ⟨_, hV.out.mul_mem g hg h hh, (completedMul_toCompletedLevel 𝒮 k g h).symm⟩

theorem completedStar_mem_gaugeGroupClosure {a : 𝒮.algebraScale.CompletedLevel (k + 2)} (ha : a ∈ gaugeGroupClosure 𝒮 k) : completedStar 𝒮 k a ∈ gaugeGroupClosure 𝒮 k := by
  refine map_mem_closure (completedStar 𝒮 k).continuous ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, (hV.out.star_mem_and_mul_star_eq_one g hg).1, (completedStar_toCompletedLevel 𝒮 k g).symm⟩

theorem completedMul_completedStar_eq_one_of_mem {a : 𝒮.algebraScale.CompletedLevel (k + 2)} (ha : a ∈ gaugeGroupClosure 𝒮 k) : completedMul 𝒮 k (completedStar 𝒮 k a) a = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
  have : gaugeGroupClosure 𝒮 k ⊆ {a | completedMul 𝒮 k (completedStar 𝒮 k a) a = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one} := by
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro _ ⟨g, hg, rfl⟩
    simp only [mem_ofPred_eq, completedStar_toCompletedLevel, completedMul_toCompletedLevel, (hV.out.star_mem_and_mul_star_eq_one g hg).2.2]
  exact this ha

instance instOneCompletedGaugeGroup : One (CompletedGaugeGroup 𝒮 k) := ⟨⟨_, toCompletedLevel_one_mem_gaugeGroupClosure 𝒮 k⟩⟩
instance instMulCompletedGaugeGroup : Mul (CompletedGaugeGroup 𝒮 k) := ⟨fun a b => ⟨_, completedMul_mem_gaugeGroupClosure 𝒮 k a.2 b.2⟩⟩
instance instInvCompletedGaugeGroup : Inv (CompletedGaugeGroup 𝒮 k) := ⟨fun a => ⟨_, completedStar_mem_gaugeGroupClosure 𝒮 k a.2⟩⟩
instance instGroupCompletedGaugeGroup : Group (CompletedGaugeGroup 𝒮 k) :=
  Group.ofLeftAxioms (fun a b c => Subtype.ext (completedMul_assoc 𝒮 k a.1 b.1 c.1))
    (fun a => Subtype.ext (toCompletedLevel_one_completedMul 𝒮 k a.1)) (fun a => Subtype.ext (completedMul_completedStar_eq_one_of_mem 𝒮 k a.2))

theorem val_one : (1 : CompletedGaugeGroup 𝒮 k).1 = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := rfl
theorem val_mul (a b : CompletedGaugeGroup 𝒮 k) : (a * b).1 = completedMul 𝒮 k a.1 b.1 := rfl
theorem val_inv (a : CompletedGaugeGroup 𝒮 k) : (a⁻¹).1 = completedStar 𝒮 k a.1 := rfl
end
end CompletedGaugeGroupConstruction
end MonopoleEquations
