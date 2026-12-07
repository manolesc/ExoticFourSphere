import MonopoleEquations.ThickenedFiniteIndexSystems.LinearPerturbationCongruence
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DegreeAdditivity
open ParametrizedGaugeSystem
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem forall_relativeSign_eq_one_congr (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (σ σ' : X → Y) (O O' : Set X)
    (hO' : IsOpen O') (hsub : O' ⊆ O) (hσ : ∀ x ∈ O', σ x = σ' x)
    (hinv : ∀ x g, x ∈ O' → 𝒢.action t g x ∈ O') (R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (s : ℝ)
    (q : (𝒢.linearPerturbationAt t σ O).OrbitSpace) (hq : q ∈ (𝒢.linearPerturbationAt t σ' O').orbitZeroSetOn {s}) :
    (∀ x, (s, x) ∈ (𝒢.linearPerturbationAt t σ O).zeroSet → (𝒢.linearPerturbationAt t σ O).toOrbitSpace (s, x) = q →
      relativeSign (R' s) (((𝒢.linearPerturbationAt t σ O).deformationOperator s x).prod 0) = 1) ↔
    (∀ x, (s, x) ∈ (𝒢.linearPerturbationAt t σ' O').zeroSet → (𝒢.linearPerturbationAt t σ' O').toOrbitSpace (s, x) = q →
      relativeSign (R' s) (((𝒢.linearPerturbationAt t σ' O').deformationOperator s x).prod 0) = 1) := by
  obtain ⟨z₀, ⟨hz₀, -⟩, rfl⟩ := hq
  have hz₀O : z₀.2 ∈ O' := ((mem_zeroSet_linearPerturbationAt _ _ _ _ _).1 hz₀).1
  constructor
  · intro h x hx hπ
    have hxO : x ∈ O' := ((mem_zeroSet_linearPerturbationAt _ _ _ _ _).1 hx).1
    rw [← deformationOperator_linearPerturbationAt_congr 𝒢 t σ σ' O O' hO' hσ s x hxO]
    exact h x ((mem_zeroSet_linearPerturbationAt_congr 𝒢 t σ σ' O O' hsub hσ (s, x) hxO).2 hx) hπ
  · intro h x hx hπ
    have hxO : x ∈ O' := (mem_iff_of_toOrbitSpace_eq 𝒢 hv t σ O O' hinv (s, x) z₀ hπ).2 hz₀O
    rw [deformationOperator_linearPerturbationAt_congr 𝒢 t σ σ' O O' hO' hσ s x hxO]
    exact h x ((mem_zeroSet_linearPerturbationAt_congr 𝒢 t σ σ' O O' hsub hσ (s, x) hxO).1 hx) hπ

open Classical in
def piecewiseSection (σ₁ σ₂ : X → Y) (P₁ : Set X) : X → Y := fun x => if x ∈ P₁ then σ₁ x else σ₂ x

theorem piecewiseSection_of_mem_left (σ₁ σ₂ : X → Y) (P₁ : Set X) : ∀ x ∈ P₁, piecewiseSection σ₁ σ₂ P₁ x = σ₁ x := fun x hx => by
  simp [piecewiseSection, hx]

theorem piecewiseSection_of_mem_right (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂) :
    ∀ x ∈ P₂, piecewiseSection σ₁ σ₂ P₁ x = σ₂ x := fun x hx => by
  simp [piecewiseSection, Set.disjoint_right.1 hd hx]

theorem piecewiseSection_eventuallyEq_left (σ₁ σ₂ : X → Y) (P₁ : Set X) (ho : IsOpen P₁) (x : X) (hx : x ∈ P₁) :
    piecewiseSection σ₁ σ₂ P₁ =ᶠ[𝓝 x] σ₁ := by
  filter_upwards [ho.mem_nhds hx] with y hy using piecewiseSection_of_mem_left σ₁ σ₂ P₁ y hy

theorem piecewiseSection_eventuallyEq_right (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂) (ho : IsOpen P₂) (x : X)
    (hx : x ∈ P₂) : piecewiseSection σ₁ σ₂ P₁ =ᶠ[𝓝 x] σ₂ := by
  filter_upwards [ho.mem_nhds hx] with y hy using piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd y hy

theorem contDiffOn_piecewiseSection (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂) (ho₁ : IsOpen P₁)
    (ho₂ : IsOpen P₂) (hs₁ : ContDiffOn ℝ ∞ σ₁ P₁) (hs₂ : ContDiffOn ℝ ∞ σ₂ P₂) :
    ContDiffOn ℝ ∞ (piecewiseSection σ₁ σ₂ P₁) (P₁ ∪ P₂) := by
  intro x hx
  rcases hx with h | h
  · exact ((hs₁.contDiffAt (ho₁.mem_nhds h)).congr_of_eventuallyEq
      (piecewiseSection_eventuallyEq_left σ₁ σ₂ P₁ ho₁ x h)).contDiffWithinAt
  · exact ((hs₂.contDiffAt (ho₂.mem_nhds h)).congr_of_eventuallyEq
      (piecewiseSection_eventuallyEq_right σ₁ σ₂ P₁ P₂ hd ho₂ x h)).contDiffWithinAt

theorem piecewiseSection_action (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂)
    (hi₁ : ∀ x g, x ∈ P₁ → 𝒢.action t g x ∈ P₁) (hi₂ : ∀ x g, x ∈ P₂ → 𝒢.action t g x ∈ P₂)
    (he₁ : ∀ x g, x ∈ P₁ → σ₁ (𝒢.action t g x) = 𝒢.equationAction g (σ₁ x))
    (he₂ : ∀ x g, x ∈ P₂ → σ₂ (𝒢.action t g x) = 𝒢.equationAction g (σ₂ x)) :
    ∀ x g, x ∈ P₁ ∪ P₂ → piecewiseSection σ₁ σ₂ P₁ (𝒢.action t g x) = 𝒢.equationAction g (piecewiseSection σ₁ σ₂ P₁ x) := by
  intro x g hx
  rcases hx with h | h
  · rw [piecewiseSection_of_mem_left σ₁ σ₂ P₁ _ (hi₁ x g h), piecewiseSection_of_mem_left σ₁ σ₂ P₁ _ h, he₁ x g h]
  · rw [piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd _ (hi₂ x g h), piecewiseSection_of_mem_right σ₁ σ₂ P₁ P₂ hd _ h, he₂ x g h]

theorem isFiniteRankLimit_fderiv_piecewiseSection (σ₁ σ₂ : X → Y) (P₁ P₂ : Set X) (hd : Disjoint P₁ P₂) (ho₁ : IsOpen P₁)
    (ho₂ : IsOpen P₂) (hc₁ : ∀ x ∈ P₁, IsFiniteRankLimit (fderiv ℝ σ₁ x)) (hc₂ : ∀ x ∈ P₂, IsFiniteRankLimit (fderiv ℝ σ₂ x)) :
    ∀ x ∈ P₁ ∪ P₂, IsFiniteRankLimit (fderiv ℝ (piecewiseSection σ₁ σ₂ P₁) x) := by
  intro x hx
  rcases hx with h | h
  · rw [(piecewiseSection_eventuallyEq_left σ₁ σ₂ P₁ ho₁ x h).fderiv_eq]; exact hc₁ x h
  · rw [(piecewiseSection_eventuallyEq_right σ₁ σ₂ P₁ P₂ hd ho₂ x h).fderiv_eq]; exact hc₂ x h

end DegreeAdditivity
end MonopoleEquations
