import MonopoleEquations.WeightedAnalysis.ContinuousExtensionNormBound
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator
open WeightedPuncturedPlane

def paramDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (B : ℝ → ℂ → A) : ℝ → ℂ → A :=
  fun t z => timeDeriv (fun q : ℝ × ℂ => B q.1 q.2) (t, z)

theorem isScaledDerivBoundedFamily_paramDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {B : ℝ → ℂ → A}
    (hB : IsScaledDerivBoundedFamily p B) : IsScaledDerivBoundedFamily p (paramDeriv B) where
  contDiffOn := contDiffOn_timeDeriv isOpen_puncturedPlane hB.contDiffOn
  scaledJetNormSq_iteratedDeriv_le := fun i k T => by
    obtain ⟨C, hC⟩ := hB.scaledJetNormSq_iteratedDeriv_le (i + 1) k T
    refine ⟨C, fun t ht z hz => ?_⟩
    have he : (fun w => iteratedDeriv i (fun s => paramDeriv B s w) t) =ᶠ[𝓝 z]
        fun w => iteratedDeriv (i + 1) (fun s => B s w) t := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      have h1 := iteratedDeriv_slice_eq_timeDeriv_iterate isOpen_puncturedPlane hw i (timeDeriv fun q : ℝ × ℂ => B q.1 q.2) (contDiffOn_timeDeriv isOpen_puncturedPlane hB.contDiffOn)
      have h2 := iteratedDeriv_slice_eq_timeDeriv_iterate isOpen_puncturedPlane hw (i + 1) (fun q : ℝ × ℂ => B q.1 q.2) hB.contDiffOn
      exact (congrFun h1 t).trans (congrFun h2 t).symm
    rw [scaledJetNormSq_congr he]
    exact hC t ht z hz

theorem hasDerivAt_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → E →L[ℝ] F} {c' : E →L[ℝ] F} {t : ℝ}
    (h : HasDerivAt c c' t) (v : E) : HasDerivAt (fun r => c r v) (c' v) t :=
  (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t h

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}

theorem exists_representsMultiplication_paramDeriv (hT : ScaledDerivBoundedCalculus) {P : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {B : ℝ → ℂ → W →L[ℝ] W'}
    {p : ℝ} (hB : IsScaledDerivBoundedFamily p B) (hR : ∀ t, RepresentsMultiplication (P t) (B t)) :
    ∃ P' : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', ∀ t, RepresentsMultiplication (P' t) (paramDeriv B t) := by
  have hdB := isScaledDerivBoundedFamily_paramDeriv hB
  have mem : ∀ t (u : rapidEquivariantSubmodule σ), (fun z => paramDeriv B t z (u.1 z)) ∈ rapidEquivariantSubmodule σ' := by
    intro t u
    have htame : IsScaledDerivBounded p (paramDeriv B t) :=
      ((hT (W →L[ℝ] W') (W →L[ℝ] W') (W →L[ℝ] W')).2.2.2.2.2.2.2.2.2.2.2.1 p _ hdB).1 t
    refine ⟨fun q => ?_, ?_, fun z => ?_⟩
    · have := (hT W (W →L[ℝ] W') W').2.2.2.2.2.1 (ContinuousLinearMap.apply ℝ W') (q - p) p u.1
        (paramDeriv B t) (u.2.1 (q - p)) htame
      simpa using this
    · simp [u.2.2.1]
    · by_cases hz : z = 0
      · subst hz; simp [u.2.2.1]
      have hz1 : z ∈ originComplement := hz
      have hz2 : -z ∈ originComplement := neg_ne_zero.2 hz
      have key : (fun s => B s z (u.1 z)) = fun s => σ' (B s (-z) (u.1 (-z))) := by
        funext s
        have h := (P s u).2.2.2 z
        rwa [hR s u z hz1, hR s u (-z) hz2] at h
      have hL : HasDerivAt (fun s => B s z (u.1 z)) (paramDeriv B t z (u.1 z)) t :=
        hasDerivAt_apply (hasDerivAt_slice_timeDeriv isOpen_puncturedPlane hB.contDiffOn hz1 t) (u.1 z)
      have hRR : HasDerivAt (fun s => σ' (B s (-z) (u.1 (-z)))) (σ' (paramDeriv B t (-z) (u.1 (-z)))) t :=
        σ'.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_apply (hasDerivAt_slice_timeDeriv isOpen_puncturedPlane hB.contDiffOn hz2 t) (u.1 (-z)))
      rw [key] at hL
      exact hL.unique hRR
  refine ⟨fun t => { toFun := fun u => ⟨_, mem t u⟩, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro u v; apply Subtype.ext; funext z; simp
  · intro c u; apply Subtype.ext; funext z; simp
  · intro t u z _; rfl
end

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
