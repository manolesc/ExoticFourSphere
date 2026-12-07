import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedSystemRegularity
open ParametrizedGaugeSystem ScaledGaugeSliceSystem

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem toOrbitSpace_eq_of_eq_action {t : ℝ} {x x' : X} (γ : G) (h : x' = 𝒢.action t γ x) : 𝒢.toOrbitSpace (t, x) = 𝒢.toOrbitSpace (t, x') :=
  Quot.sound ⟨rfl, γ, h⟩

theorem deformationOperator_surjective_of_linearizedEquation_surjective [Fact OrbitDirectionsEquivariant] (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.zeroSet)
    (hs : Function.Surjective (𝒢.linearizedEquation t x)) : Function.Surjective (𝒢.deformationOperator t x) := by
  have hDd := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t x hz.1).1 hz.2
  obtain ⟨e, he⟩ := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  rintro ⟨y, w⟩
  obtain ⟨v, hv⟩ := hs y
  refine ⟨v + 𝒢.infinitesimalAction t x (e.symm (w - 𝒢.gaugeFixing t x v)), ?_⟩
  have h1 : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x (e.symm (w - 𝒢.gaugeFixing t x v))) = 0 := by
    have := congrArg (fun T : L →L[ℝ] Y => T (e.symm (w - 𝒢.gaugeFixing t x v))) hDd
    simpa using this
  have h2 : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x (e.symm (w - 𝒢.gaugeFixing t x v))) = w - 𝒢.gaugeFixing t x v := by
    have := congrArg (fun T : L →L[ℝ] L' => T (e.symm (w - 𝒢.gaugeFixing t x v))) he
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    exact this.symm
  simp only [ParametrizedGaugeSystem.deformationOperator, ContinuousLinearMap.prod_apply, map_add, h1, h2, hv]
  ext <;> simp

theorem isInvertible_of_surjective_of_index_eq_zero [Fact IndexCalculus] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) (hF : IsFiniteIndex T)
    (hi : index T = 0) (hs : Function.Surjective T) : T.IsInvertible :=
  ((Fact.out : IndexCalculus) E F T).2.1 hF hi (Or.inr (LinearMap.range_eq_top.mpr hs))

theorem isInvertible_of_injective_of_index_eq_zero [Fact IndexCalculus] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) (hF : IsFiniteIndex T)
    (hi : index T = 0) (hs : Function.Injective T) : T.IsInvertible :=
  ((Fact.out : IndexCalculus) E F T).2.1 hF hi (Or.inl (LinearMap.ker_eq_bot.mpr hs))

theorem bijective_of_isInvertible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (h : T.IsInvertible) :
    Function.Bijective T := by
  obtain ⟨e, rfl⟩ := h
  exact e.bijective

theorem linearizedEquation_surjective_of_deformationOperator_surjective {t : ℝ} {x : X} (h : Function.Surjective (𝒢.deformationOperator t x)) :
    Function.Surjective (𝒢.linearizedEquation t x) := by
  intro y
  obtain ⟨v, hv⟩ := h (y, 0)
  exact ⟨v, congrArg Prod.fst hv⟩

theorem isEquivariantPerturbation_mono {O O' : Set (ℝ × X)} {σ : ℝ → X → Y} (h : 𝒢.IsEquivariantPerturbation O σ) (hsub : O' ⊆ O) : 𝒢.IsEquivariantPerturbation O' σ :=
  ⟨h.contDiffOn.mono hsub, fun t x g hx => h.apply_action_eq t x g (hsub hx), fun t x hx => h.isFiniteRankLimit_fderiv t x (hsub hx)⟩

theorem isEquivariantPerturbation_neg_linearCombination {n : ℕ} (σs : Fin n → ℝ → X → Y) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O)
    (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σs j)) (l : RealCoordinateSpace n) : 𝒢.IsEquivariantPerturbation O (fun t x => -∑ j, l j • σs j t x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ContDiffOn.sum fun j _ => (hP j).contDiffOn.const_smul (l j)).neg
  · intro t x g hx
    rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hP j).apply_action_eq t x g hx, map_smul]
  · intro t x hx
    exact (RegularPerturbationExistence.isOpen_and_equivariant_neg_sum_smul_perturbation 𝒢 σs O hO hP t l {x | (t, x) ∈ O} (fun _ => Iff.rfl)
      (fun x => -∑ j, l j • σs j t x) rfl).2.2.2.2 x hx
end

end PerturbedSystemRegularity
end MonopoleEquations
