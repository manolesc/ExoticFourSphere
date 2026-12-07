import MonopoleEquations.ThickenedFiniteIndexSystems.AugmentedCompletedLevelDerivative
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AugmentedLinearizationSurjectivity
open InnerProductScale ThickeningData

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)} {σ : ℝ → SX → SY}
  {κ : ℝ → SX → RealCoordinateSpace q} {ix : Fin q → Fin N}

lemma fieldEquation_augment_apply (t : ℝ) (z : 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k) :
    (T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t z =
      ((𝒢.fieldEquation t z.1 - (T.perturbation t z.1 z.2 - completedPerturbation 𝒮 k σ t z.1),
        𝒮.configScale.smoothExtensionInto (k + 1) κ t z.1 - Θ.constraintProjection k ix z.2), T.kernelOperator t z.1 z.2) := by
  simp only [EquivariantKernelBundle.fieldEquation, ParametrizedGaugeSystem.perturbAndAugment, EquivariantKernelBundle.augment, ContinuousLinearMap.prod_apply, Prod.mk_sub_mk]
  congr 2
  abel

lemma constraintProjection_toExtendedLevel (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) (j : Fin q) : Θ.constraintProjection k ix (Θ.toExtendedLevel k ξ) j = ξ.2.2 (ix j) := by
  simp [ThickeningData.constraintProjection, ThickeningData.toExtendedLevel, coordinateProjection_apply]

variable [Fact ContinuousExtensionProperties] [Fact ThickeningCompletionSmoothValues] [Fact CompletedPerturbationIsAdmissible] [Fact SmoothExtensionClosedUnderOperations] [Fact LevelCompletionExtendsSmoothData]

lemma smoothExtensionInto_toCompletedLevel (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hok : ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ) (t : ℝ) (w : SX) :
    𝒮.configScale.smoothExtensionInto (k + 1) κ t (𝒮.configScale.toCompletedLevel (k + 1) w) = κ t w :=
  ((((Fact.out : SmoothExtensionClosedUnderOperations) SX 𝒮.configScale SY 𝒮.equationScale (RealCoordinateSpace q) (RealCoordinateSpace q)).1 κ hok.constraint_extendsSmoothly).1 (k + 1) (by omega)).1.2 t w

lemma completedPerturbation_toCompletedLevel (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hok : ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ)
    (t : ℝ) (w : SX) : completedPerturbation 𝒮 k σ t (𝒮.configScale.toCompletedLevel (k + 1) w) = 𝒮.equationScale.toCompletedLevel k (σ t w) := by
  have ep := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hok
  have sv := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have h := ep.2.2.2.1 t w
  rw [(sv.2.2.2.2 t w).1, map_add] at h
  exact add_left_cancel h

lemma fieldEquation_augment_eq_zero_iff_isExtendedZero (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hok : ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ)
    (hΘ : Θ.IsAdmissible 𝒮) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    (T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t
      (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ) = 0 ↔ Θ.IsExtendedZero 𝒮 σ κ ix t u ξ := by
  have stv := (Fact.out : ThickeningCompletionSmoothValues) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have ep := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hok
  rw [fieldEquation_augment_apply]
  have e1 : 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) - (T.perturbation t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ) -
      completedPerturbation 𝒮 k σ t (𝒮.configScale.toCompletedLevel (k + 1) u)) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u + σ t u - Θ.perturbation t u ξ) := by
    rw [map_sub, ← ep.2.2.2.1 t u, ((stv t u).1 ξ).2.1]; abel
  simp only
  rw [e1, ((stv t u).1 ξ).1, smoothExtensionInto_toCompletedLevel h𝒮 hk hok]
  simp only [Prod.mk_eq_zero, map_eq_zero_iff _ (toCompletedLevel_injective _ _), sub_eq_zero]
  unfold ThickeningData.IsExtendedZero
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h3, fun j => ?_⟩
    rw [h2, constraintProjection_toExtendedLevel]
  · rintro ⟨h1, h3, h2⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    ext j
    rw [h2, constraintProjection_toExtendedLevel]

end
end AugmentedLinearizationSurjectivity
end MonopoleEquations
