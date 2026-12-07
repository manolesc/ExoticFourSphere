import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

namespace RelativeSignPathInvariance
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem relativeSign_eq_one_of_continuousOn_isInvertible [Fact RelativeSignCalculus] (T : ℝ → E →L[ℝ] F) (hT : ContinuousOn T (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (T s).IsInvertible ∧ IsFiniteRankLimit (T s - T 0)) :
    relativeSign (T 0) (T 1) = 1 := by
  have hA := (Fact.out : RelativeSignCalculus) E F
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn (fun s => relativeSign (T 0) (T s)) (Icc 0 1) := by
    intro s hs
    have hev := (hA.2.2 (T 0) (T s) (h 0 h0).1 (h s hs).1 (h s hs).2).1
    have ht : Tendsto (fun u => (T 0, T u)) (𝓝[Icc 0 1] s) (𝓝 (T 0, T s)) :=
      tendsto_const_nhds.prodMk_nhds (hT s hs)
    have hev2 : (fun _ => relativeSign (T 0) (T s)) =ᶠ[𝓝[Icc 0 1] s] (fun u => relativeSign (T 0) (T u)) := by
      filter_upwards [ht.eventually hev, self_mem_nhdsWithin] with u hu hu'
      exact (hu (h u hu').2).symm
    exact Tendsto.congr' hev2 tendsto_const_nhds
  have hconst := isPreconnected_Icc.constant hc h0 h1
  rw [← hconst]
  exact hA.1 (T 0) (h 0 h0).1

theorem relativeSign_eq_one_of_segment_injective [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] (T₀ T₁ : E →L[ℝ] F)
    (hF : IsFiniteIndex T₀) (hi : index T₀ = 0) (hC : IsFiniteRankLimit (T₁ - T₀))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective ((1 - s) • T₀ + s • T₁ : E →L[ℝ] F)) :
    T₀.IsInvertible ∧ T₁.IsInvertible ∧ relativeSign T₀ T₁ = 1 := by
  have hI := (Fact.out : ApproximableIsClosedIdeal) E F F
  have hS := (Fact.out : IndexStability) E F
  have hAl := (Fact.out : IndexCalculus) E F
  set R : ℝ → E →L[ℝ] F := fun s => (1 - s) • T₀ + s • T₁ with hR
  have hRe : ∀ s, R s = T₀ + s • (T₁ - T₀) := by
    intro s; simp only [hR, sub_smul, one_smul, smul_sub]; abel
  have hR0 : R 0 = T₀ := by simp [hR]
  have hR1 : R 1 = T₁ := by simp [hR]
  have hCs : ∀ s : ℝ, IsFiniteRankLimit (R s - R 0) := by
    intro s; rw [hRe s, hR0, add_sub_cancel_left]; exact hI.2.2.1 s _ hC
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, (R s).IsInvertible := by
    intro s hs
    have hK : IsCompactOperator (s • (T₁ - T₀)) := hI.2.2.2.2.2.2.2.1 _ (hI.2.2.1 s _ hC)
    obtain ⟨hFs, his⟩ := (hS T₀ hF).2.1 _ hK
    rw [← hRe s] at hFs his
    refine (hAl (R s)).2.1 hFs (his.trans hi) (Or.inl ?_)
    exact LinearMap.ker_eq_bot.mpr (hinj s hs)
  have hcont : ContinuousOn R (Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [hR]; fun_prop
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key := relativeSign_eq_one_of_continuousOn_isInvertible R hcont (fun s hs => ⟨hinv s hs, hCs s⟩)
  refine ⟨hR0 ▸ hinv 0 h0, hR1 ▸ hinv 1 h1, ?_⟩
  rw [hR0, hR1] at key; exact key
end RelativeSignPathInvariance

theorem relativeSignConstantOnPaths_holds [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] : RelativeSignConstantOnPaths := by
  intro E _ _ _ F _ _ _
  exact ⟨fun T hT h => RelativeSignPathInvariance.relativeSign_eq_one_of_continuousOn_isInvertible T hT h,
    fun T₀ T₁ hF hi hC hinj => RelativeSignPathInvariance.relativeSign_eq_one_of_segment_injective T₀ T₁ hF hi hC hinj⟩

instance instFactRelativeSignConstantOnPaths
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] : Fact RelativeSignConstantOnPaths :=
  ⟨relativeSignConstantOnPaths_holds⟩

end MonopoleEquations
