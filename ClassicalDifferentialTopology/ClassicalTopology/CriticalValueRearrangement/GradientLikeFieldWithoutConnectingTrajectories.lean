import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NoConnectingTrajectory
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldExistence

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

universe u

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

theorem exists_gradientLikeField_noConnectingTrajectory (ξ : C.GradientLikeInteriorVectorField T.toFun) {p q : C.total}
    (hp : p ∈ T.criticalSet) (hq : q ∈ T.criticalSet) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < 1)
    (hpv : T.toFun p ∈ Ioo a₀ b₀) (hqv : T.toFun q ∈ Ioo a₀ b₀) (hlt : T.toFun p < T.toFun q)
    (honly : ∀ z ∈ T.criticalSet, T.toFun z ∈ Ioo a₀ b₀ → z = p ∨ z = q)
    (hind : T.index q hq ≤ T.index p hp) (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ ξ' : C.GradientLikeInteriorVectorField T.toFun,
      (∀ x : ManifoldInterior n C.total, T.toFun x ∉ Ioo (T.toFun p) (T.toFun q) → ξ'.vectorField x = ξ.vectorField x) ∧
      NoConnectingTrajectory ξ'.vectorField ⟨p, T.criticalSet_subset_interior hp⟩ ⟨q, T.criticalSet_subset_interior hq⟩ ∧
      NoConnectingTrajectory ξ'.vectorField ⟨q, T.criticalSet_subset_interior hq⟩ ⟨p, T.criticalSet_subset_interior hp⟩ := by
  set M := ManifoldInterior n C.total
  set F : M → ℝ := T.toFun ∘ Subtype.val with hF_def
  have hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F := T.contMDiff_comp_val
  let p' : M := ⟨p, T.criticalSet_subset_interior hp⟩
  let q' : M := ⟨q, T.criticalSet_subset_interior hq⟩
  have hp' : IsCriticalPoint (𝓡 (n + 1)) F p' := (T.isCriticalPoint_comp_val_iff_mem_criticalSet p').2 hp
  have hq' : IsCriticalPoint (𝓡 (n + 1)) F q' := (T.isCriticalPoint_comp_val_iff_mem_criticalSet q').2 hq
  have hK : IsCompact (F ⁻¹' Icc a₀ b₀) :=
    isCompact_preimage_comp_interior_val_Icc T.contMDiff.continuous T.toFun_eq_zero_or_eq_one_of_mem_boundary ha₀ hb₀
  have honly' : ∀ z : M, IsCriticalPoint (𝓡 (n + 1)) F z → F z ∈ Ioo a₀ b₀ → z = p' ∨ z = q' := by
    intro z hz hzv
    rcases honly z ((T.isCriticalPoint_comp_val_iff_mem_criticalSet z).1 hz) hzv with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  obtain ⟨ξ', h1, h2, h3, h4, h5⟩ := CriticalValueRearrangement.exists_vectorField_noConnectingTrajectory hF ξ.contMDiff_vectorField
    ξ.isGradientLike hK hp' hq' hpv hqv hlt honly' hind htrans
  exact ⟨⟨ξ', h1, h2⟩, h3, h4, h5⟩

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
