import MonopoleEquations.ThickenedFiniteIndexSystems.PiecewiseSectionZeroCount
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace DegreeAdditivity
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem isOrientedIndexZero_restrictDomain [Fact OperationsPreserveAdmissibility] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hR : 𝒢.IsOrientedIndexZero R) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) : (𝒢.restrictDomain O).IsOrientedIndexZero R := by
  have h := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hR.isAdmissible).2.1 O hO
  exact ⟨h.1, h.2.1 hR.cutoffPerturbable, h.2.2 0 R hR.invariantOrientation⟩

theorem hasDegree_restrictDomain_iff [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hR : 𝒢.IsOrientedIndexZero R) (t : ℝ) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hZ : 𝒢.zeroSetOn {t} ⊆ O) (n : ℤ) :
    𝒢.HasDegree R t n ↔ (𝒢.restrictDomain O).HasDegree R t n := by
  have hV := (isOrientedIndexZero_restrictDomain 𝒢 R hR O hO).isAdmissible
  have hm := (Fact.out : SameGermAlongZerosInvariance) X Y L L' G 𝒢 hR.isAdmissible R t
  have hmr := hm.2.2 (𝒢.restrictDomain O) R t hV (hm.2.1 O hO hZ)
  refine ⟨hmr.2.2.2.2.2 n, ?_⟩
  exact (((Fact.out : SameGermAlongZerosInvariance) X Y L L' G (𝒢.restrictDomain O) hV R t).2.2 𝒢 R t hR.isAdmissible hmr.1).2.2.2.2.2 n

theorem exists_linearPerturbation_of_hasDegree_restrictDomain [Fact OperationsPreserveAdmissibility] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] (𝒢 : ParametrizedGaugeSystem X Y L L' G)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.IsOrientedIndexZero R) (t : ℝ) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O)
    (n : ℤ) (hd : (𝒢.restrictDomain O).HasDegree R t n) :
    ∃ (σ : X → Y) (P : Set X), IsOpen P ∧ (∀ x g, x ∈ P → 𝒢.action t g x ∈ P) ∧
      (∀ x ∈ P, (t, x) ∈ 𝒢.domain ∧ (t, x) ∈ O) ∧ (∀ x, (t, x) ∈ 𝒢.zeroSet → (t, x) ∈ O → x ∈ P) ∧
      ContDiffOn ℝ ∞ σ P ∧ (∀ x g, x ∈ P → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) ∧
      (∀ x ∈ P, IsFiniteRankLimit (fderiv ℝ σ x)) ∧ IsCompact ((𝒢.linearPerturbationAt t σ P).orbitZeroSetOn (Icc 0 1)) ∧
      (𝒢.linearPerturbationAt t σ P).IsRegularAt 1 ∧ n = (𝒢.linearPerturbationAt t σ P).signedZeroCount (fun _ => R t) 1 := by
  have hG := isOrientedIndexZero_restrictDomain 𝒢 R hR O hO
  have hB := (Fact.out : DegreeWellDefined) X Y L L' G (𝒢.restrictDomain O) R hG t
  have hc := hB.2.2.2.1.2 ⟨n, hd⟩
  obtain ⟨σ, P, hPo, hPi, hPΩ, hPZ, hσs, hσe, hσc, hK, hReg⟩ :=
    (Fact.out : ExistsRegularLinearPerturbation) X Y L L' G (𝒢.restrictDomain O) R hG t hc
  refine ⟨σ, P, hPo, hPi, hPΩ, fun x hx hxO => hPZ x (And.intro (And.intro hx.1 hxO) hx.2),
    hσs, hσe, hσc, hK, hReg, ?_⟩
  exact hB.2.2.1 _ _ hd (hB.2.2.2.2.2 σ P hPo hPi hPΩ hPZ hσs hσe hσc hK hReg)

theorem hasDegree_add_of_disjoint [Fact OperationsPreserveAdmissibility] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] (𝒢 : ParametrizedGaugeSystem X Y L L' G)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.IsOrientedIndexZero R) (t : ℝ) (O₁ O₂ : Set (ℝ × X)) (n₁ n₂ : ℤ)
    (h₁ : 𝒢.IsOpenInvariant O₁) (h₂ : 𝒢.IsOpenInvariant O₂) (hd : Disjoint O₁ O₂) (hZ : 𝒢.zeroSetOn {t} ⊆ O₁ ∪ O₂)
    (hd₁ : (𝒢.restrictDomain O₁).HasDegree R t n₁) (hd₂ : (𝒢.restrictDomain O₂).HasDegree R t n₂) :
    𝒢.HasDegree R t (n₁ + n₂) := by
  obtain ⟨σ₁, P₁, hP₁o, hP₁i, hP₁Ω, hP₁Z, hσ₁s, hσ₁e, hσ₁c, hK₁, hReg₁, rfl⟩ :=
    exists_linearPerturbation_of_hasDegree_restrictDomain 𝒢 R hR t O₁ h₁ n₁ hd₁
  obtain ⟨σ₂, P₂, hP₂o, hP₂i, hP₂Ω, hP₂Z, hσ₂s, hσ₂e, hσ₂c, hK₂, hReg₂, rfl⟩ :=
    exists_linearPerturbation_of_hasDegree_restrictDomain 𝒢 R hR t O₂ h₂ n₂ hd₂
  have hPd : Disjoint P₁ P₂ := Set.disjoint_left.2 fun x hx1 hx2 =>
    Set.disjoint_left.1 hd (hP₁Ω x hx1).2 (hP₂Ω x hx2).2
  have hB := (Fact.out : DegreeWellDefined) X Y L L' G 𝒢 R hR t
  rw [← signedZeroCount_piecewiseSection 𝒢 hR.isAdmissible t σ₁ σ₂ P₁ P₂ hPd hP₁o hP₂o hP₁i hP₂i (fun _ => R t) hReg₁ hReg₂]
  refine hB.2.2.2.2.2 (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂) (hP₁o.union hP₂o) ?_ ?_ ?_
    (contDiffOn_piecewiseSection σ₁ σ₂ P₁ P₂ hPd hP₁o hP₂o hσ₁s hσ₂s)
    (piecewiseSection_action 𝒢 t σ₁ σ₂ P₁ P₂ hPd hP₁i hP₂i hσ₁e hσ₂e)
    (isFiniteRankLimit_fderiv_piecewiseSection σ₁ σ₂ P₁ P₂ hPd hP₁o hP₂o hσ₁c hσ₂c)
    (isCompact_orbitZeroSetOn_piecewiseSection 𝒢 t σ₁ σ₂ P₁ P₂ hPd _ hK₁ hK₂) (isRegularAt_piecewiseSection 𝒢 t σ₁ σ₂ P₁ P₂ hPd hP₁o hP₂o hReg₁ hReg₂)
  · intro x g hx
    rcases hx with h | h
    · exact Or.inl (hP₁i x g h)
    · exact Or.inr (hP₂i x g h)
  · intro x hx
    rcases hx with h | h
    · exact (hP₁Ω x h).1
    · exact (hP₂Ω x h).1
  · intro x hx
    rcases @hZ (t, x) (And.intro hx (mem_singleton t)) with h | h
    · exact Or.inl (hP₁Z x hx h)
    · exact Or.inr (hP₂Z x hx h)

end DegreeAdditivity

open DegreeAdditivity in
theorem degreeExcisionAdditivity_holds [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] : DegreeExcisionAdditivity := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR t O₁ O₂ n₁ n₂ h₁ h₂
  exact ⟨fun hZ => hasDegree_restrictDomain_iff 𝒢 R hR t O₁ h₁ hZ n₁,
    fun hd hZ hd₁ hd₂ => hasDegree_add_of_disjoint 𝒢 R hR t O₁ O₂ n₁ n₂ h₁ h₂ hd hZ hd₁ hd₂⟩

instance instFactDegreeExcisionAdditivity [Fact SameGermAlongZerosInvariance] [Fact OperationsPreserveAdmissibility]
    [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] : Fact DegreeExcisionAdditivity := ⟨degreeExcisionAdditivity_holds⟩

end MonopoleEquations
