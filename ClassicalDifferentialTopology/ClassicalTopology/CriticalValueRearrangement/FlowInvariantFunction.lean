import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IsolatedCriticalPair
import Mathlib.Geometry.Manifold.PartitionOfUnity

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

namespace GradientSlabData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

omit [SigmaCompactSpace M] in
lemma directionalDeriv_vectorField_eq_zero_of_flow_invariant {μ : M → ℝ} {x : M} (hμ : MDifferentiableAt I 𝓘(ℝ, ℝ) μ x)
    (hinv : ∀ s, μ (S.cutoffFlow s x) = μ x) (hxw : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    tangentDeriv I μ x (S.vectorField x) = 0 := by
  have h1 : HasDerivAt (μ ∘ fun t => S.cutoffFlow t x) (mfderiv I 𝓘(ℝ, ℝ) μ (S.cutoffFlow 0 x) (S.cutoffField (S.cutoffFlow 0 x))) 0 :=
    (S.isMIntegralCurve_cutoffFlow x).hasDerivAt_comp 0 (by rw [S.cutoffFlow_zero]; exact hμ)
  have h2 : HasDerivAt (μ ∘ fun t => S.cutoffFlow t x) 0 0 := by
    have : (μ ∘ fun t => S.cutoffFlow t x) = fun _ => μ x := funext fun t => hinv t
    rw [this]; exact hasDerivAt_const 0 _
  have h3 := h1.unique h2
  rw [S.cutoffFlow_zero, S.cutoffField_apply, map_smul] at h3
  have h4 : S.cutoff (S.heightFunction x) * tangentDeriv I μ x (S.vectorField x) = 0 := h3
  exact (mul_eq_zero.1 h4).resolve_left (S.cutoff_pos hxw).ne'

namespace IsolatedCriticalPair

variable (T : S.IsolatedCriticalPair p q b)
include T

theorem exists_flowInvariant_separating_function (hK : NoConnectingTrajectory S.vectorField p q)
    (hproj : ContMDiffOn I I ∞ (S.levelProjection b) (S.orbitsMeetingLevel b)) :
    ∃ μ : M → ℝ, (∀ x, μ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ μ x) ∧
      (∀ x, S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → tangentDeriv I μ x (S.vectorField x) = 0) ∧
      (∀ s x, μ (S.cutoffFlow s x) = μ x) ∧ (μ =ᶠ[𝓝 p] fun _ => 0) ∧ (μ =ᶠ[𝓝 q] fun _ => 1) := by
  classical
  haveI : LocallyCompactSpace H := I.locallyCompactSpace
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hb := T.regularInteriorLevel_level
  obtain ⟨ρ, hρ0, hρ1, hρ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    (S.isClosed_levelSetFlowAbove b (S.heightFunction p)) (S.isClosed_levelSetFlowBelow b (S.heightFunction q)) (T.disjoint_levelSetFlowAbove_levelSetFlowBelow hK)
  obtain ⟨Np, hNpo, hLNp, hNp⟩ : ∃ N, IsOpen N ∧ S.levelSetFlowAbove b (S.heightFunction p) ⊆ N ∧ ∀ z ∈ N, ρ z = 0 := by
    obtain ⟨U, hU, h⟩ := mem_nhdsSet_iff_exists.1 hρ0
    exact ⟨U, hU, h.1, fun z hz => h.2 hz⟩
  obtain ⟨Nq, hNqo, hLNq, hNq⟩ : ∃ N, IsOpen N ∧ S.levelSetFlowBelow b (S.heightFunction q) ⊆ N ∧ ∀ z ∈ N, ρ z = 1 := by
    obtain ⟨U, hU, h⟩ := mem_nhdsSet_iff_exists.1 hρ1
    exact ⟨U, hU, h.1, fun z hz => h.2 hz⟩
  let μ : M → ℝ := fun x => if x ∈ S.orbitsMeetingLevel b then ρ (S.levelProjection b x) else if S.heightFunction x < b then 0 else 1
  have hμSat : ∀ {x}, x ∈ S.orbitsMeetingLevel b → μ x = ρ (S.levelProjection b x) := fun hx => by simp only [μ, if_pos hx]
  have hμBelow : ∀ {x}, x ∈ S.orbitsBelowLevel b → μ x = 0 := fun hx => by
    simp only [μ, if_neg (not_mem_orbitsMeetingLevel_of_mem_orbitsBelowLevel hx), if_pos (heightFunction_lt_of_mem_orbitsBelowLevel hx)]
  have hμAbove : ∀ {x}, x ∈ S.orbitsAboveLevel b → μ x = 1 := fun hx => by
    simp only [μ, if_neg (not_mem_orbitsMeetingLevel_of_mem_orbitsAboveLevel hx), if_neg (not_lt.2 (lt_heightFunction_of_mem_orbitsAboveLevel hx).le)]
  have hlocBelow : ∀ {x}, x ∈ S.orbitsBelowLevel b → S.lower + S.margin < S.heightFunction x → μ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx hxw
    filter_upwards [T.eventually_mem_orbitsBelowLevel_or_levelProjection_mem hNpo hLNp hx hxw] with y hy
    rcases hy with hy | ⟨hyS, hyN⟩
    · exact hμBelow hy
    · rw [hμSat hyS, hNp _ hyN]
  have hlocAbove : ∀ {x}, x ∈ S.orbitsAboveLevel b → S.heightFunction x < S.upper - S.margin → μ =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx hxw
    filter_upwards [T.eventually_mem_orbitsAboveLevel_or_levelProjection_mem hNqo hLNq hx hxw] with y hy
    rcases hy with hy | ⟨hyS, hyN⟩
    · exact hμAbove hy
    · rw [hμSat hyS, hNq _ hyN]
  have hlocSat : ∀ {x}, x ∈ S.orbitsMeetingLevel b → μ =ᶠ[𝓝 x] fun y => ρ (S.levelProjection b y) := by
    intro x hx
    filter_upwards [hb.isOpen_orbitsMeetingLevel.mem_nhds hx] with y hy
    exact hμSat hy
  have hsmooth : ∀ x, S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ μ x := by
    intro x hxw
    rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) x with hS | hB | hA
    · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => ρ (S.levelProjection b y)) x :=
        ρ.contMDiff.contMDiffAt.comp x ((hproj x hS).contMDiffAt (hb.isOpen_orbitsMeetingLevel.mem_nhds hS))
      exact h1.congr_of_eventuallyEq (hlocSat hS)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hlocBelow hB hxw.1)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hlocAbove hA hxw.2)
  have hinv : ∀ s x, μ (S.cutoffFlow s x) = μ x := by
    intro s x
    rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) x with hS | hB | hA
    · rw [hμSat hS, hμSat ((flow_mem_orbitsMeetingLevel_iff s).2 hS), hb.levelProjection_flow hS]
    · rw [hμBelow hB, hμBelow ((flow_mem_orbitsBelowLevel_iff s).2 hB)]
    · rw [hμAbove hA, hμAbove ((flow_mem_orbitsAboveLevel_iff s).2 hA)]
  refine ⟨μ, fun x => ?_, hsmooth, fun x hxw => ?_, hinv, ?_, ?_⟩
  · rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) x with hS | hB | hA
    · rw [hμSat hS]; exact hρ01 _
    · rw [hμBelow hB]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hμAbove hA]; exact ⟨zero_le_one, le_rfl⟩
  · exact directionalDeriv_vectorField_eq_zero_of_flow_invariant ((hsmooth x hxw).mdifferentiableAt (by simp)) (fun s => hinv s x) hxw
  · exact hlocBelow T.lowerCriticalPoint_mem_orbitsBelowLevel T.heightFunction_lowerCriticalPoint_mem_Ioo.1
  · exact hlocAbove T.upperCriticalPoint_mem_orbitsAboveLevel T.heightFunction_upperCriticalPoint_mem_Ioo.2

end IsolatedCriticalPair

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
