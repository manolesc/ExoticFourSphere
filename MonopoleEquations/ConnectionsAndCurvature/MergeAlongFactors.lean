import MonopoleEquations.ConnectionsAndCurvature.FactorRestrictionConnections
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜}

def embedAlong (σ : Fin s' → Fin s) : InfinitesimalGaugeAlgebra r s' →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  piLpCLM (Sum.elim (fun p => piLpProj ℝ (Sum.inl p : GaugeAlgebraBasisIndex r s'))
    (fun b => if h : ∃ b', σ b' = b then piLpProj ℝ (Sum.inr h.choose : GaugeAlgebraBasisIndex r s') else 0))

def complementProj (σ : Fin s' → Fin s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  piLpCLM (Sum.elim (fun _ => 0) (fun b => if ∃ b', σ b' = b then 0 else piLpProj ℝ (Sum.inr b : GaugeAlgebraBasisIndex r s)))

def mergeAlong (σ : Fin s' → Fin s) (A' : GaugePotential r s') (A₀ : GaugePotential r s) : GaugePotential r s :=
  fun x => pullbackTensorMap 1 (embedAlong σ) (A' x) + pullbackTensorMap 1 (complementProj σ) (A₀ x)

theorem mergeAlong_apply (A' : GaugePotential r s') (A₀ : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    mergeAlong σ A' A₀ x i = embedAlong σ (A' x i) + complementProj σ (A₀ x i) := by
  simp [mergeAlong, cotangentTensorMap_one_apply]

theorem restrict_mergeAlong (hσ : Function.Injective σ) (A' : GaugePotential r s') (A₀ : GaugePotential r s) :
    (fun x => GaugePotential.restrict σ (mergeAlong σ A' A₀) x) = A' := by
  funext x
  refine PiLp.ext fun i => ?_
  ext α
  rw [gaugePotential_restrict_apply, infinitesimalGaugeAlgebra_restrict_apply, mergeAlong_apply]
  rcases α with p | b
  · simp [embedAlong, complementProj, piLpCLM_apply]
  · have h1 : ∃ b', σ b' = σ b := ⟨b, rfl⟩
    have h2 : h1.choose = b := hσ h1.choose_spec
    simp only [embedAlong, complementProj, Sum.map_inr, PiLp.add_apply, piLpCLM_apply, Sum.elim_inr, dif_pos h1,
      if_pos h1, h2, piLpProj_apply, ContinuousLinearMap.zero_apply, add_zero]

theorem mergeAlong_inr_of_not_mem_range (A' : GaugePotential r s') (A₀ : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) {b : Fin s}
    (hb : b ∉ Set.range σ) : mergeAlong σ A' A₀ x i (.inr b) = A₀ x i (.inr b) := by
  have hb' : ¬ ∃ b', σ b' = b := hb
  rw [mergeAlong_apply]
  simp only [embedAlong, complementProj, PiLp.add_apply, piLpCLM_apply, Sum.elim_inr, dif_neg hb', if_neg hb',
    piLpProj_apply, ContinuousLinearMap.zero_apply, zero_add]

theorem exists_sumMap_eq_or_inr_not_mem_range (α : GaugeAlgebraBasisIndex r s) :
    (∃ α', (Sum.map id σ α' : GaugeAlgebraBasisIndex r s) = α) ∨ ∃ b, α = .inr b ∧ b ∉ Set.range σ := by
  rcases α with p | b
  · exact Or.inl ⟨.inl p, rfl⟩
  · by_cases hb : b ∈ Set.range σ
    · obtain ⟨b', rfl⟩ := hb; exact Or.inl ⟨.inr b', rfl⟩
    · exact Or.inr ⟨b, rfl, hb⟩

theorem isConnection_mergeAlong_and_restrict (h : IsSubrepresentation P' P σ ι ρ) (M : CompatibleMetric B) (M' : CompatibleMetric B') (hres : IsRestriction σ B B')
    (he : M'.frame = M.frame) {A' : Fin 𝒜.numCharts → GaugePotential r s'} (hA' : M'.IsConnection A') {A₀ : Fin 𝒜.numCharts → GaugePotential r s}
    (hA₀ : M.IsConnection A₀) :
    M.IsConnection (fun a => mergeAlong σ (A' a) (A₀ a)) ∧ ∀ a, GaugePotential.restrict σ (mergeAlong σ (A' a) (A₀ a)) = A' a := by
  have hr : ∀ a, GaugePotential.restrict σ (mergeAlong σ (A' a) (A₀ a)) = A' a := fun a => restrict_mergeAlong h.injective_factorIndex _ _
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, hr⟩
  · exact ((pullbackTensorMap 1 (embedAlong σ)).contDiff.comp_contDiffOn (hA'.smooth a)).add
      ((pullbackTensorMap 1 (complementProj σ)).contDiff.comp_contDiffOn (hA₀.smooth a))
  · refine PiLp.ext fun i => ?_
    ext α
    rcases exists_sumMap_eq_or_inr_not_mem_range (σ := σ) α with ⟨α', rfl⟩ | ⟨b', rfl, hb⟩
    · have e1 : mergeAlong σ (A' a) (A₀ a) x i (Sum.map id σ α') = A' a x i α' := by
        have := congrArg (fun A : GaugePotential r s' => A x i α') (hr a)
        simp only at this
        rw [← this, gaugePotential_restrict_apply, infinitesimalGaugeAlgebra_restrict_apply]
      have e2 : transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (mergeAlong σ (A' b) (A₀ b)) x i (Sum.map id σ α') =
          GaugePotential.restrict σ (transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (mergeAlong σ (A' b) (A₀ b))) x i α' := by
        rw [gaugePotential_restrict_apply, infinitesimalGaugeAlgebra_restrict_apply]
      rw [e1, e2, restrict_transitionPotential σ _ _ _ _ (differentiableAt_gaugePart_liftedTransition a b hx), hr b, ← liftedTransition_eq_restrict hres, ← he,
        ← hA'.eq_transitionPotential a b x hx]
    · have e1 : mergeAlong σ (A' a) (A₀ a) x i (.inr b') = A₀ a x i (.inr b') := mergeAlong_inr_of_not_mem_range _ _ _ _ hb
      rw [e1, transitionPotential_inr_congr _ _ _ (fun j => mergeAlong_inr_of_not_mem_range _ _ _ j hb) i, ← hA₀.eq_transitionPotential a b x hx]

end FactorRestriction
end MonopoleEquations
