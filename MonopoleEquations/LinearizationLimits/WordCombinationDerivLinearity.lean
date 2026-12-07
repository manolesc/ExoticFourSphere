import MonopoleEquations.LinearizationLimits.WordCombinationLinearMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isConstantBundleMap_of_commute {L : V →L[ℝ] V} (hq : ∀ a, L * P.quaternionMul a = P.quaternionMul a * L) (ha : ∀ g, L * P.groupAction g = P.groupAction g * L) :
    B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle L := by
  intro a b x _
  change (P.quaternionMul _ * P.groupAction _) * L = L * (P.quaternionMul _ * P.groupAction _)
  rw [mul_assoc, ← ha, ← mul_assoc, ← hq, mul_assoc]

theorem isConstantBundleMap_blockProjection {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (E.blockProjection β) :=
  isConstantBundleMap_of_commute (fun a => (hE.blocks.isEquivariantProjection β).2.2.1 a) (fun g => (hE.blocks.isEquivariantProjection β).2.2.2 g)

theorem hom_sum_smul_projection {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (c : Fin E.numBlocks → ℝ) : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle (∑ β, c β • E.blockProjection β) :=
  isConstantBundleMap_of_commute (fun a => sum_smul_mul_comm_of_mul_comm c E.blockProjection _ fun β => (hE.blocks.isEquivariantProjection β).2.2.1 a)
    (fun g => sum_smul_mul_comm_of_mul_comm c E.blockProjection _ fun β => (hE.blocks.isEquivariantProjection β).2.2.2 g)

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (k : ℝ) : 𝒜.IsContinuous fun a x => k * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem differentiableAt_directSum_fst {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).fst) x :=
  (WithLp.fstL 2 ℝ W W').differentiableAt.comp x h

theorem differentiableAt_directSum_snd {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).snd) x :=
  (WithLp.sndL 2 ℝ W W').differentiableAt.comp x h

theorem exists_linearMap_eq_wordValueDeriv (hDV : WordValueDerivIsOrderZero) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V)
    (hp : p.IsAdmissible B) (hc : M.IsSmoothConfigurationSection c) : ∃ K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections),
      ∀ i u, (K i u).1 = M.wordValueDeriv p.shift c u.1 (p.word i) := by
  choose K _ hK _ using fun i => hDV r s V X P 𝒜 B M hP p.shift c hp.1 hc (p.word i) (hp.2.1 i)
  exact ⟨K, hK⟩

theorem wordCombinationDeriv_eq_sum_smul (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift c u.1 (p.word i)) (γ : StandardInnerSpace p.numWords) (u : B.configCocycle.smoothSections) :
    p.wordCombinationDeriv M c γ u.1 = ((∑ i, γ i • K i u : B.positiveFieldCocycle.smoothSections) : 𝒜.LocalFamily (DeformationDomainFiber r s V)) := by
  funext a x
  simp [ThickeningChoice.wordCombinationDeriv, hK, Finset.sum_apply]

theorem wordCombinationDeriv_add_smul (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (K : Fin p.numWords → (B.configCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections))
    (hK : ∀ i u, (K i u).1 = M.wordValueDeriv p.shift c u.1 (p.word i)) (γ : StandardInnerSpace p.numWords) {u u' : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : u ∈ B.configCocycle.smoothSections) (hu' : u' ∈ B.configCocycle.smoothSections) (k : ℝ) :
    p.wordCombinationDeriv M c γ (u + k • u') = p.wordCombinationDeriv M c γ u + k • p.wordCombinationDeriv M c γ u' := by
  have h : (∑ i, γ i • K i (⟨u, hu⟩ + k • ⟨u', hu'⟩) : B.positiveFieldCocycle.smoothSections) =
      (∑ i, γ i • K i ⟨u, hu⟩) + k • ∑ i, γ i • K i ⟨u', hu'⟩ := by
    simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have e := wordCombinationDeriv_eq_sum_smul M p c K hK γ (⟨u, hu⟩ + k • ⟨u', hu'⟩)
  rw [h] at e
  have e1 : p.wordCombinationDeriv M c γ u = _ := wordCombinationDeriv_eq_sum_smul M p c K hK γ ⟨u, hu⟩
  have e2 : p.wordCombinationDeriv M c γ u' = _ := wordCombinationDeriv_eq_sum_smul M p c K hK γ ⟨u', hu'⟩
  rw [e1, e2]
  exact e

theorem wordCombination_add_smul (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ γ' : StandardInnerSpace p.numWords) (k : ℝ) :
    p.wordCombination M c (γ + k • γ') = p.wordCombination M c γ + k • p.wordCombination M c γ' := by
  have := map_add (wordCombinationLinearMap p M c) γ (k • γ')
  rw [map_smul] at this
  exact this

end
end WordCombinationLinearity
end MonopoleEquations
