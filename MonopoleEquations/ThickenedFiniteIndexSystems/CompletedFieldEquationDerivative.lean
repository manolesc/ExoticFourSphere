import MonopoleEquations.ThickenedFiniteIndexSystems.TransversalityFieldEquationDerivative
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open InnerProductScale ContinuousLinearMap

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}
  [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact InclusionProperties] [Fact LevelCompletionGlobalAxioms] [Fact ThickeningCompletionFiniteIndexProperties] [Fact LevelCompletionExtendsSmoothData]

lemma fderiv_fieldEquation_toCompletedLevel (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hΘ : Θ.IsAdmissible 𝒮)
    (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) (v : SX)
    (η : SW × RealCoordinateSpace N × RealCoordinateSpace N) (y' : SY) (h' : SP) (hy' : 𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y')
    (hh' : Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h') :
    fderiv ℝ (T.fieldEquation 𝒢 t) (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ) (𝒮.configScale.toCompletedLevel (k + 1) v, Θ.toExtendedLevel k η) =
      (𝒮.equationScale.toCompletedLevel k (𝒮.linearizedEquation t u v - y' - Θ.perturbation t u η), Θ.targetScale.toCompletedLevel k (h' + Θ.kernelOperator t u η)) := by
  set x := 𝒮.configScale.toCompletedLevel (k + 1) u with hx
  set ζ := Θ.toExtendedLevel k ξ with hζ
  set q' : 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k := (𝒮.configScale.toCompletedLevel (k + 1) v, Θ.toExtendedLevel k η) with hq'
  set Dd := fderiv ℝ (T.fieldEquation 𝒢 t) (x, ζ) with hDd
  have hdiff : HasFDerivAt (T.fieldEquation 𝒢 t) Dd (x, ζ) :=
    (hasFDerivAt_fieldEquation hV hk hR hΘ hT t x ζ).differentiableAt.hasFDerivAt
  have h2 := hdiff.comp_hasDerivAt_of_eq 0 (hasDerivAt_add_smul (x, ζ) q' 0) (by simp)
  set Lincl := (𝒮.equationScale.inclusion k 0).prodMap (Θ.targetScale.inclusion k 0) with hL
  have h3 := Lincl.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hSV := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  have hpt : ∀ s : ℝ, (x, ζ) + s • q' = (𝒮.configScale.toCompletedLevel (k + 1) (u + s • v), Θ.toExtendedLevel k (ξ + s • η)) := by
    intro s
    simp only [hx, hζ, hq', ThickeningData.toExtendedLevel, Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  have hfun : (⇑Lincl ∘ (T.fieldEquation 𝒢 t ∘ fun s : ℝ => (x, ζ) + s • q')) = fun s : ℝ =>
      ((𝒮.equationScale.toCompletedLevel 0 (𝒮.equation t u) + s • 𝒮.equationScale.toCompletedLevel 0 (𝒮.linearizedEquation t u v) + (s * s) • 𝒮.equationScale.toCompletedLevel 0 (𝒮.quadraticTerm t v v)) -
        (𝒮.equationScale.toCompletedLevel 0 (Θ.perturbation t (u + s • v) ξ) + s • 𝒮.equationScale.toCompletedLevel 0 (Θ.perturbation t (u + s • v) η)),
       Θ.targetScale.toCompletedLevel 0 (Θ.kernelOperator t (u + s • v) ξ) + s • Θ.targetScale.toCompletedLevel 0 (Θ.kernelOperator t (u + s • v) η)) := by
    funext s
    simp only [Function.comp_apply]
    rw [hpt s]
    simp only [EquivariantKernelBundle.fieldEquation]
    rw [(hSV.2.2.2.2 t (u + s • v)).1, perturbation_toCompletedLevel_toExtendedLevel hΘ hk hT, kernelOperator_toCompletedLevel_toExtendedLevel hΘ hk hT]
    simp only [hL, coe_prodMap', Prod.map, map_sub, inclusion_toCompletedLevel _ (Nat.zero_le k)]
    rw [equation_add_smul, perturbation_add_smul, kernelOperator_add_smul]
    simp only [map_add, map_smul]
  rw [hfun] at h3
  obtain ⟨yη, hη', hη, hPη⟩ := exists_hasDirectionalDerivAtLevelZero_perturbation hV hΘ t u η v
  have hsm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (g' : E),
      HasDerivAt g g' 0 → HasDerivAt (fun s : ℝ => s • g s) (g 0) 0 := by
    intro E _ _ g g' hg
    exact ((hasDerivAt_id (0 : ℝ)).smul hg).congr_deriv (by simp)
  have hE := hsm _ _ hη
  have hP := hsm _ _ hPη
  simp only [zero_smul, add_zero] at hE hP
  have hG := ((hasDerivAt_add_smul_add_mul_smul (𝒮.equationScale.toCompletedLevel 0 (𝒮.equation t u)) (𝒮.equationScale.toCompletedLevel 0 (𝒮.linearizedEquation t u v))
    (𝒮.equationScale.toCompletedLevel 0 (𝒮.quadraticTerm t v v))).sub ((show HasDerivAt _ _ _ from hy').add hE)).prodMk
    ((show HasDerivAt _ _ _ from hh').add hP)
  have huniq := h3.unique hG
  have hinj : Function.Injective Lincl := by
    rw [hL, coe_prodMap']
    exact (((Fact.out : InclusionProperties) SY 𝒮.equationScale).1 hV.equation_isAdmissible.hasInjectiveInclusion k 0 (Nat.zero_le k)).prodMap
      (((Fact.out : InclusionProperties) SP Θ.targetScale).1 hΘ.targetScale_isAdmissible.hasInjectiveInclusion k 0 (Nat.zero_le k))
  apply hinj
  rw [huniq, hL, coe_prodMap', Prod.map, inclusion_toCompletedLevel _ (Nat.zero_le k), inclusion_toCompletedLevel _ (Nat.zero_le k)]
  simp only [map_sub, map_add, sub_sub]

end
end CompletedThickeningTransversality
end MonopoleEquations
