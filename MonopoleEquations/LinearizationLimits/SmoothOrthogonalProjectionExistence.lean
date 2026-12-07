import MonopoleEquations.LinearizationLimits.SmoothProjectionClosedSpan
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
open SmoothOrthogonalProjection

theorem existsSmoothOrthogonalProjection [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : ExistsSmoothOrthogonalProjection := by
  intro S _ _ σ A T hG hT hs hb hA
  have hE : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have h := exists_toCompletedLevel_eq_starProjection σ hE hI A T hG hT hs hb hA
  refine ⟨smoothProjection σ hE A h, ?_⟩
  have hQ := fun u => toCompletedLevel_smoothProjection σ hE A h u
  have inj := toCompletedLevel_injective σ hE 0
  have hT0 := isBoundedLinear_zero_zero_of_zero_one σ hE T (hb 0)
  have hTA : ∀ a ∈ A, σ.toCompletedLevel 0 (T a) ∈ closedSpan σ A := fun a ha => toCompletedLevel_mem_closedSpan σ A _ (hA a ha)
  have hc := starProjection_continuousExtension_comm σ hE A T T hT0 hT0 hs hTA hTA
  refine ⟨fun u => ?_, fun u v => ?_, fun a ha => ?_, fun f hf => ?_, fun y hy => ?_, fun u => ?_,
    fun K hK hKA u hu => ?_, fun K Ks hK hKs hadj hKA u => ?_⟩
  · apply inj
    rw [hQ, hQ, Submodule.starProjection_eq_self_iff]
    exact Submodule.starProjection_apply_mem _ _
  · rw [← inner_toCompletedLevel σ hE, ← inner_toCompletedLevel σ hE, hQ, hQ, Submodule.inner_starProjection_left_eq_right]
  · apply inj
    rw [hQ, Submodule.starProjection_eq_self_iff]
    exact toCompletedLevel_mem_closedSpan σ A a ha
  · apply inj
    rw [hQ]
    have hw : σ.continuousExtension σ 0 0 T (σ.toCompletedLevel 0 f - (closedSpan σ A).starProjection (σ.toCompletedLevel 0 f)) = 0 := by
      rw [map_sub, ← hc, continuousExtension_toCompletedLevel σ hE 0 0 T hT0,
        (Submodule.starProjection_eq_self_iff).2 (toCompletedLevel_mem_closedSpan σ A _ hf), sub_self]
    have hz : σ.toCompletedLevel 0 f - (closedSpan σ A).starProjection (σ.toCompletedLevel 0 f) = 0 := by
      refine eq_zero_of_inner_denseRange (denseRange_toCompletedLevel σ hE 0) _ (fun s => ?_)
      obtain ⟨t, rfl⟩ := hT.2 s
      rw [← continuousExtension_toCompletedLevel σ hE 0 0 T hT0, ← inner_continuousExtension_eq_of_adjoint σ hE T T hT0 hT0 hs, hw, inner_zero_left]
    exact (sub_eq_zero.1 hz).symm
  · apply inj
    rw [hQ, map_zero, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    intro w hw
    have hle : closedSpan σ A ≤ (ℝ ∙ σ.toCompletedLevel 0 y)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_toCompletedLevel σ hE]
        exact hy a ha
      · exact Submodule.isClosed_orthogonal _
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle hw)
  · apply inj
    rw [hQ, ← continuousExtension_toCompletedLevel σ hE 0 0 T hT0, hc, ← hQ u, continuousExtension_toCompletedLevel σ hE 0 0 T hT0]
  · apply inj
    have hKA' : ∀ a ∈ A, σ.toCompletedLevel 0 (K a) ∈ closedSpan σ A := fun a ha => by
      rw [← hKA a ha, hQ]; exact Submodule.starProjection_apply_mem _ _
    have hu' : σ.toCompletedLevel 0 u ∈ closedSpan σ A := by
      rw [← hu, hQ]; exact Submodule.starProjection_apply_mem _ _
    rw [hQ, Submodule.starProjection_eq_self_iff, ← continuousExtension_toCompletedLevel σ hE 0 0 K hK]
    exact continuousExtension_mem_closedSpan σ hE A K hK hKA' _ hu'
  · apply inj
    have h1 : ∀ a ∈ A, σ.toCompletedLevel 0 (K a) ∈ closedSpan σ A := fun a ha => by
      rw [← (hKA a ha).1, hQ]; exact Submodule.starProjection_apply_mem _ _
    have h2 : ∀ a ∈ A, σ.toCompletedLevel 0 (Ks a) ∈ closedSpan σ A := fun a ha => by
      rw [← (hKA a ha).2, hQ]; exact Submodule.starProjection_apply_mem _ _
    rw [hQ, ← continuousExtension_toCompletedLevel σ hE 0 0 K hK, starProjection_continuousExtension_comm σ hE A K Ks hK hKs hadj h1 h2, ← hQ u,
      continuousExtension_toCompletedLevel σ hE 0 0 K hK]

instance instFactSmoothProjection [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : Fact ExistsSmoothOrthogonalProjection :=
  ⟨existsSmoothOrthogonalProjection⟩

end MonopoleEquations
