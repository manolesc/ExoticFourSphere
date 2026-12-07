import MonopoleEquations.ThickenedFiniteIndexSystems.PiecewiseSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DegreeAdditivity
open ParametrizedGaugeSystem
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem zeroSetOn_piecewiseSection_union (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂)
    (S : Set ℝ) : (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).zeroSetOn S =
      (𝒢.linearPerturbationAt t σ₁ P₁).zeroSetOn S ∪ (𝒢.linearPerturbationAt t σ₂ P₂).zeroSetOn S := by
  have e₁ := piecewiseSection_of_mem_left σ₁ σ₂ P₁
  have e₂ := piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd
  ext z
  simp only [ParametrizedGaugeSystem.zeroSetOn, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hz, hs⟩
    rcases ((mem_zeroSet_linearPerturbationAt _ _ _ _ z).1 hz).1 with h | h
    · exact Or.inl ⟨(mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₁ _ P₁ subset_union_left e₁ z h).1 hz, hs⟩
    · exact Or.inr ⟨(mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₂ _ P₂ subset_union_right e₂ z h).1 hz, hs⟩
  · rintro (⟨hz, hs⟩ | ⟨hz, hs⟩)
    · exact ⟨(mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₁ _ P₁ subset_union_left e₁ z ((mem_zeroSet_linearPerturbationAt _ _ _ _ z).1 hz).1).2 hz, hs⟩
    · exact ⟨(mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₂ _ P₂ subset_union_right e₂ z ((mem_zeroSet_linearPerturbationAt _ _ _ _ z).1 hz).1).2 hz, hs⟩

theorem orbitZeroSetOn_piecewiseSection_union (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂)
    (S : Set ℝ) : (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).orbitZeroSetOn S =
      ((𝒢.linearPerturbationAt t σ₁ P₁).orbitZeroSetOn S ∪ (𝒢.linearPerturbationAt t σ₂ P₂).orbitZeroSetOn S : Set (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).OrbitSpace) := by
  unfold ParametrizedGaugeSystem.orbitZeroSetOn
  rw [zeroSetOn_piecewiseSection_union 𝒢 t σ₁ σ₂ P₁ P₂ hd S, image_union]
  rfl

theorem disjoint_orbitZeroSetOn_of_disjoint (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X)
    (hd : Disjoint P₁ P₂) (hi₁ : ∀ x g, x ∈ P₁ → 𝒢.action t g x ∈ P₁) (S : Set ℝ) :
    Disjoint ((𝒢.linearPerturbationAt t σ₁ P₁).orbitZeroSetOn S : Set (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).OrbitSpace)
      ((𝒢.linearPerturbationAt t σ₂ P₂).orbitZeroSetOn S) := by
  refine Set.disjoint_left.2 ?_
  rintro q ⟨z₁, ⟨hz₁, -⟩, rfl⟩ ⟨z₂, ⟨hz₂, -⟩, he⟩
  have h1 : z₁.2 ∈ P₁ := ((mem_zeroSet_linearPerturbationAt _ _ _ _ _).1 hz₁).1
  have h2 : z₂.2 ∈ P₂ := ((mem_zeroSet_linearPerturbationAt _ _ _ _ _).1 hz₂).1
  have := (mem_iff_of_toOrbitSpace_eq 𝒢 hv t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂) P₁ hi₁ z₂ z₁ he).2 h1
  exact Set.disjoint_left.1 hd this h2

theorem isCompact_orbitZeroSetOn_piecewiseSection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂)
    (S : Set ℝ) (h₁ : IsCompact ((𝒢.linearPerturbationAt t σ₁ P₁).orbitZeroSetOn S)) (h₂ : IsCompact ((𝒢.linearPerturbationAt t σ₂ P₂).orbitZeroSetOn S)) :
    IsCompact ((𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).orbitZeroSetOn S) := by
  rw [orbitZeroSetOn_piecewiseSection_union 𝒢 t σ₁ σ₂ P₁ P₂ hd S]
  exact h₁.union h₂

theorem isRegularAt_piecewiseSection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂)
    (ho₁ : IsOpen P₁) (ho₂ : IsOpen P₂)
    (h₁ : (𝒢.linearPerturbationAt t σ₁ P₁).IsRegularAt 1) (h₂ : (𝒢.linearPerturbationAt t σ₂ P₂).IsRegularAt 1) :
    (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).IsRegularAt 1 := by
  have e₁ := piecewiseSection_of_mem_left σ₁ σ₂ P₁
  have e₂ := piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd
  refine ⟨?_, ?_⟩
  · rw [orbitZeroSetOn_piecewiseSection_union 𝒢 t σ₁ σ₂ P₁ P₂ hd]
    exact h₁.1.union h₂.1
  · intro x hx
    rcases ((mem_zeroSet_linearPerturbationAt _ _ _ _ _).1 hx).1 with h | h
    · rw [linearizedEquation_linearPerturbationAt_congr 𝒢 t _ σ₁ _ P₁ ho₁ e₁ 1 x h]
      exact h₁.2 x ((mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₁ _ P₁ subset_union_left e₁ (1, x) h).1 hx)
    · rw [linearizedEquation_linearPerturbationAt_congr 𝒢 t _ σ₂ _ P₂ ho₂ e₂ 1 x h]
      exact h₂.2 x ((mem_zeroSet_linearPerturbationAt_congr 𝒢 t _ σ₂ _ P₂ subset_union_right e₂ (1, x) h).1 hx)

theorem signedZeroCount_piecewiseSection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X)
    (hd : Disjoint P₁ P₂) (ho₁ : IsOpen P₁) (ho₂ : IsOpen P₂)
    (hi₁ : ∀ x g, x ∈ P₁ → 𝒢.action t g x ∈ P₁) (hi₂ : ∀ x g, x ∈ P₂ → 𝒢.action t g x ∈ P₂)
    (R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (h₁ : (𝒢.linearPerturbationAt t σ₁ P₁).IsRegularAt 1) (h₂ : (𝒢.linearPerturbationAt t σ₂ P₂).IsRegularAt 1) :
    (𝒢.linearPerturbationAt t (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂)).signedZeroCount R' 1 = (𝒢.linearPerturbationAt t σ₁ P₁).signedZeroCount R' 1 + (𝒢.linearPerturbationAt t σ₂ P₂).signedZeroCount R' 1 := by
  have e₁ := piecewiseSection_of_mem_left σ₁ σ₂ P₁
  have e₂ := piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd
  unfold ParametrizedGaugeSystem.signedZeroCount
  rw [orbitZeroSetOn_piecewiseSection_union 𝒢 t σ₁ σ₂ P₁ P₂ hd]
  refine Eq.trans (finsum_mem_union ?_ ?_ ?_) ?_
  · exact disjoint_orbitZeroSetOn_of_disjoint 𝒢 hv t σ₁ σ₂ P₁ P₂ hd hi₁ _
  · exact h₁.1
  · exact h₂.1
  congr 1
  · apply finsum_mem_congr rfl
    intro q hq
    rw [forall_relativeSign_eq_one_congr 𝒢 hv t _ σ₁ _ P₁ ho₁ subset_union_left e₁ hi₁ R' 1 q hq]
  · apply finsum_mem_congr rfl
    intro q hq
    rw [forall_relativeSign_eq_one_congr 𝒢 hv t _ σ₂ _ P₂ ho₂ subset_union_right e₂ hi₂ R' 1 q hq]

end DegreeAdditivity
end MonopoleEquations
