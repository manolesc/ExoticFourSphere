import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningLinearization
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem isOpen_trivialThickening_domain (hO : 𝒢.IsOpenInvariant O) : IsOpen (𝒢.trivialThickening σ O ε).domain := by
  show IsOpen ((fun z : ℝ × X × RealCoordinateSpace N => (z.1, z.2.1)) ⁻¹' O ∩ {z | ‖z.2.2‖ < ε})
  exact (hO.1.preimage (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

theorem isFiniteIndex_trivialThickening_and_index_eq (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hΩ : IsOpen 𝒢.domain)
    (hsmF : ContDiffOn ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) 𝒢.domain)
    (hfred : ∀ t x, (t, x) ∈ 𝒢.domain → IsFiniteIndex (𝒢.deformationOperator t x)) {t : ℝ} {p : X × RealCoordinateSpace N}
    (hp : (t, p) ∈ (𝒢.trivialThickening σ O ε).domain) :
    IsFiniteIndex ((𝒢.trivialThickening σ O ε).deformationOperator t p) ∧ index ((𝒢.trivialThickening σ O ε).deformationOperator t p) = index (𝒢.deformationOperator t p.1) + N := by
  have hp1 : (t, p.1) ∈ O := hp.1
  rw [deformationOperator_trivialThickening 𝒢 σ O ε t p (differentiableAt_of_contDiffOn_uncurry 𝒢.fieldEquation hΩ hsmF (hOΩ hp1))
    (fun i => differentiableAt_of_contDiffOn_uncurry (σ i) hO.1 (hP i).contDiffOn hp1)]
  have hf := isFiniteIndex_comp_fst_and_index_eq hI (hfred _ _ (hOΩ hp1)) N
  have hK : IsFiniteRankLimit ((-perturbationDeriv σ t p).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')) :=
    isFiniteRankLimit_prod hC (isFiniteRankLimit_neg hC (isFiniteRankLimit_perturbationDeriv σ hC t p fun i => (hP i).isFiniteRankLimit_fderiv t p.1 hp1)) isFiniteRankLimit_zero
  have := isFiniteIndex_add_and_index_eq hC hS hf.1 hK
  exact ⟨this.1, this.2.trans hf.2⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [Group G] in
theorem isCompl_prod_of_isCompl {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A B : Submodule ℝ E} (h : IsCompl A B) :
    IsCompl (A.prod (⊥ : Submodule ℝ F)) (B.prod ⊤) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨a, b⟩ h1 h2
    simp only [Submodule.mem_prod, Submodule.mem_bot] at h1 h2
    have : a = 0 := (Submodule.disjoint_def.1 h.1) a h1.1 h2.1
    simp [this, h1.2]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    rintro ⟨a, b⟩
    have ha : a ∈ A ⊔ B := by rw [codisjoint_iff.1 h.2]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
    exact Submodule.mem_sup.2 ⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, (z, b), ⟨hz, trivial⟩, by simp⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem contDiffOn_trivialThickening_fieldEquation (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i))
    (hsmF : ContDiffOn ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) 𝒢.domain) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X × RealCoordinateSpace N => (𝒢.trivialThickening σ O ε).fieldEquation z.1 z.2) (𝒢.trivialThickening σ O ε).domain := by
  have hpr : ContDiff ℝ ∞ (fun z : ℝ × X × RealCoordinateSpace N => (z.1, z.2.1)) := by fun_prop
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × X × RealCoordinateSpace N => 𝒢.fieldEquation z.1 z.2.1) (𝒢.trivialThickening σ O ε).domain :=
    hsmF.comp hpr.contDiffOn (fun z hz => hOΩ hz.1)
  have h2 : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X × RealCoordinateSpace N => σ i z.1 z.2.1) (𝒢.trivialThickening σ O ε).domain :=
    fun i => (hP i).contDiffOn.comp hpr.contDiffOn (fun z hz => hz.1)
  have h3 : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X × RealCoordinateSpace N => z.2.2 i) := fun i =>
    (EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ).contDiff.comp (by fun_prop)
  exact h1.sub (ContDiffOn.sum fun i _ => (h3 i).contDiffOn.smul (h2 i))

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem trivialThickening_fieldEquation_action (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i))
    (heqF : ∀ t x g, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x))
    (t : ℝ) (x : X × RealCoordinateSpace N) (g : G) (h : (t, x) ∈ (𝒢.trivialThickening σ O ε).domain) :
    (𝒢.trivialThickening σ O ε).fieldEquation t ((𝒢.trivialThickening σ O ε).action t g x) =
      (𝒢.trivialThickening σ O ε).equationAction g ((𝒢.trivialThickening σ O ε).fieldEquation t x) := by
  have h1 : (t, x.1) ∈ O := h.1
  show 𝒢.fieldEquation t (𝒢.action t g x.1) - ∑ i, x.2 i • σ i t (𝒢.action t g x.1) =
    𝒢.equationAction g (𝒢.fieldEquation t x.1 - ∑ i, x.2 i • σ i t x.1)
  rw [heqF t x.1 g (hOΩ h1), map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hP i).apply_action_eq t x.1 g h1, map_smul]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem contDiff_trivialThickening_action_expMap (hsme : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) :
    ContDiff ℝ ∞ fun z : L × ℝ × X × RealCoordinateSpace N =>
      (𝒢.trivialThickening σ O ε).action z.2.1 ((𝒢.trivialThickening σ O ε).expMap z.1) z.2.2 :=
  (hsme.comp (by fun_prop : ContDiff ℝ ∞ fun z : L × ℝ × X × RealCoordinateSpace N => (z.1, z.2.1, z.2.2.1))).prodMk
    (by fun_prop)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem trivialThickening_action_sub_action (haff : ∀ t g x y, 𝒢.action t g x - 𝒢.action t g y = 𝒢.configurationAction g (x - y))
    (t : ℝ) (g : G) (x y : X × RealCoordinateSpace N) :
    (𝒢.trivialThickening σ O ε).action t g x - (𝒢.trivialThickening σ O ε).action t g y = (𝒢.trivialThickening σ O ε).configurationAction g (x - y) := by
  refine Prod.ext ?_ ?_
  · simp [ParametrizedGaugeSystem.trivialThickening, haff]
  · simp [ParametrizedGaugeSystem.trivialThickening]

end TrivialThickeningValidity
end MonopoleEquations
