import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DegreeAdditivity
open ParametrizedGaugeSystem
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem action_mem_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (U : Set X)
    (hU : ∀ x g, x ∈ U → 𝒢.action t g x ∈ U) (g : G) (x : X) : 𝒢.action t g x ∈ U ↔ x ∈ U := by
  refine ⟨fun h => ?_, fun h => hU x g h⟩
  have := hU _ g⁻¹ h
  rwa [← hv.act_mul, inv_mul_cancel, hv.act_one] at this

theorem mem_iff_of_toOrbitSpace_eq (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (t : ℝ) (σ : X → Y) (O U : Set X)
    (hU : ∀ x g, x ∈ U → 𝒢.action t g x ∈ U) (z z' : ℝ × X)
    (h : (𝒢.linearPerturbationAt t σ O).toOrbitSpace z = (𝒢.linearPerturbationAt t σ O).toOrbitSpace z') : z.2 ∈ U ↔ z'.2 ∈ U := by
  have h2 := Quot.eqvGen_exact (r := fun z z' : ℝ × X => z'.1 = z.1 ∧ ∃ g, z'.2 = (𝒢.linearPerturbationAt t σ O).action z.1 g z.2) h
  clear h
  induction h2 with
  | rel a b hab =>
    obtain ⟨-, g, hg⟩ := hab
    rw [hg]
    exact (action_mem_iff 𝒢 hv t U hU g a.2).symm
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem linearizedEquation_linearPerturbationAt_congr (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ σ' : X → Y) (O O' : Set X) (hO' : IsOpen O')
    (hσ : ∀ x ∈ O', σ x = σ' x) (s : ℝ) (x : X) (hx : x ∈ O') :
    (𝒢.linearPerturbationAt t σ O).linearizedEquation s x = (𝒢.linearPerturbationAt t σ' O').linearizedEquation s x := by
  unfold linearizedEquation
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hO'.mem_nhds hx] with y hy
  show 𝒢.fieldEquation t y + s • σ y = 𝒢.fieldEquation t y + s • σ' y
  rw [hσ y hy]

theorem deformationOperator_linearPerturbationAt_congr (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ σ' : X → Y) (O O' : Set X) (hO' : IsOpen O')
    (hσ : ∀ x ∈ O', σ x = σ' x) (s : ℝ) (x : X) (hx : x ∈ O') :
    (𝒢.linearPerturbationAt t σ O).deformationOperator s x = (𝒢.linearPerturbationAt t σ' O').deformationOperator s x := by
  unfold deformationOperator
  rw [linearizedEquation_linearPerturbationAt_congr 𝒢 t σ σ' O O' hO' hσ s x hx]
  rfl

theorem mem_zeroSet_linearPerturbationAt (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ : X → Y) (O : Set X) (z : ℝ × X) :
    z ∈ (𝒢.linearPerturbationAt t σ O).zeroSet ↔ z.2 ∈ O ∧ 𝒢.fieldEquation t z.2 + z.1 • σ z.2 = 0 := by
  show (z.1 ∈ univ ∧ z.2 ∈ O) ∧ 𝒢.fieldEquation t z.2 + z.1 • σ z.2 = 0 ↔ _
  simp

theorem mem_zeroSet_linearPerturbationAt_congr (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (σ σ' : X → Y) (O O' : Set X) (hsub : O' ⊆ O)
    (hσ : ∀ x ∈ O', σ x = σ' x) (z : ℝ × X) (hx : z.2 ∈ O') :
    z ∈ (𝒢.linearPerturbationAt t σ O).zeroSet ↔ z ∈ (𝒢.linearPerturbationAt t σ' O').zeroSet := by
  rw [mem_zeroSet_linearPerturbationAt, mem_zeroSet_linearPerturbationAt, hσ _ hx]
  exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨hsub hx, h.2⟩⟩

end DegreeAdditivity
end MonopoleEquations
