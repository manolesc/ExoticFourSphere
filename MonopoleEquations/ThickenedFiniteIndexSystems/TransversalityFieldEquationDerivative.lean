import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.TransversalityKernelOperatorCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.TransversalityFiniteIndexProduct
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
  [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus] [Fact InclusionProperties]

lemma exists_hasDirectionalDerivAtLevelZero_perturbation (hV : 𝒮.IsAdmissible) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) (v : SX) :
    ∃ y' h', 𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h' := by
  obtain ⟨y', hy⟩ := exists_hasDirectionalDerivAtLevelZero_sub_sum hV.equation_isAdmissible Θ.thickeningEquationSection (fun i => (hΘ.correction_lifts i).2) t (Θ.sectionInclusion ξ.1) 0
    (fun i => -ξ.2.2 i) u v
  obtain ⟨h', hh⟩ := exists_hasDirectionalDerivAtLevelZero_sub_sum hΘ.targetScale_isAdmissible Θ.thickeningSection (fun i => (hΘ.correction_lifts i).1) t (Θ.operator.baseOperator t ξ.1)
    (Θ.operator.coupling.flip ξ.1) (fun i => ξ.2.1 i) u v
  refine ⟨y', h', ?_, ?_⟩
  · convert hy using 2
    simp [ThickeningData.perturbation, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · convert hh using 2
    simp [ThickeningData.kernelOperator, AffineFirstOrderOperator.eval]

lemma equation_add_smul (t s : ℝ) (u v : SX) :
    𝒮.equation t (u + s • v) = 𝒮.equation t u + s • 𝒮.linearizedEquation t u v + (s * s) • 𝒮.quadraticTerm t v v := by
  simp only [ScaledGaugeSystem.equation, ScaledGaugeSystem.linearizedEquation, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply]
  module

lemma perturbation_add_smul (t s : ℝ) (w : SX) (ζ₁ ζ₂ : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    Θ.perturbation t w (ζ₁ + s • ζ₂) = Θ.perturbation t w ζ₁ + s • Θ.perturbation t w ζ₂ := by
  simp only [ThickeningData.perturbation, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  module

lemma kernelOperator_add_smul (t s : ℝ) (w : SX) (ζ₁ ζ₂ : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    Θ.kernelOperator t w (ζ₁ + s • ζ₂) = Θ.kernelOperator t w ζ₁ + s • Θ.kernelOperator t w ζ₂ := by
  simp only [ThickeningData.kernelOperator, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  module

lemma hasDerivAt_add_smul_add_mul_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b c : E) :
    HasDerivAt (fun s : ℝ => a + s • b + (s * s) • c) b 0 := by
  have := (hasDerivAt_add_smul a b 0).add (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).smul_const c)
  exact this.congr_deriv (by simp)

variable [Fact LevelCompletionGlobalAxioms] [Fact ThickeningCompletionFiniteIndexProperties]

lemma hasFDerivAt_fieldEquation (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hΘ : Θ.IsAdmissible 𝒮)
    (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ζ : Θ.ExtendedLevel k) :
    HasFDerivAt (T.fieldEquation 𝒢 t)
      ((𝒢.linearizedEquation t x ∘L fst ℝ _ _ - (fderiv ℝ (fun y => T.perturbation t y ζ) x ∘L fst ℝ _ _ +
        T.perturbation t x ∘L snd ℝ _ _)).prod
        (fderiv ℝ (fun y => T.kernelOperator t y ζ) x ∘L fst ℝ _ _ + T.kernelOperator t x ∘L snd ℝ _ _)) (x, ζ) := by
  have hSF := (Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR
  have dslice : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : ℝ → 𝒮.configScale.CompletedLevel (k + 1) → Z),
      ContDiff ℝ ∞ (fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => f z.1 z.2) → Differentiable ℝ (f t) :=
    fun f hf => (hf.differentiable (by simp)).comp (differentiable_const t |>.prodMk differentiable_id)
  have hF : HasFDerivAt (𝒢.fieldEquation t) (𝒢.linearizedEquation t x) x := (dslice 𝒢.fieldEquation hPre.contDiff_fieldEquation x).hasFDerivAt
  have hEv := hasFDerivAt_uncurry_apply (T.perturbation t) x ζ (dslice T.perturbation hSF.2.1 x)
  have hP := hasFDerivAt_uncurry_apply (T.kernelOperator t) x ζ (dslice T.kernelOperator hSF.1 x)
  exact ((hF.comp (x, ζ) hasFDerivAt_fst).sub hEv).prodMk hP

end
end CompletedThickeningTransversality
end MonopoleEquations
