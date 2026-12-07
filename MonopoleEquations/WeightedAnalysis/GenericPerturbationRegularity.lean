import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Topology
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace PerturbationSpan

lemma ext_of_eqOn_puncturedPlane {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W}
    (a b : rapidEquivariantSubmodule σ) (h : ∀ z ∈ originComplement, a.1 z = b.1 z) : a = b := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [a.2.2.1, b.2.2.1]
  · exact h z hz

lemma perturbation_eq_of_representsPerturbation {D : CouplingPath} {e : ℂ → BoundedPolynomialMap} {N N' : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry}
    {DN DN' : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry} (h : D.RepresentsPerturbation e N DN) (h' : D.RepresentsPerturbation e N' DN')
    (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : N s u = N' s u :=
  ext_of_eqOn_puncturedPlane _ _ fun z hz => by rw [h.perturbation_apply s u z hz, h'.perturbation_apply s u z hz]

lemma perturbationsSpanCokernel_mono {SX SY SL SZ SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SZ] [Module ℝ SZ] [AddCommGroup SA] [Module ℝ SA]
    [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SZ SA ST) {n₀ n : ℕ}
    (N₀ : Fin n₀ → ℝ → SX → SY) (N : Fin n → ℝ → SX → SY) (t : ℝ) (f : Fin n₀ → Fin n)
    (hf : ∀ i, N (f i) = N₀ i) (h : 𝒮.PerturbationsSpanCokernel N₀ t) : 𝒮.PerturbationsSpanCokernel N t := by
  intro u hu y
  obtain ⟨v, c, hy⟩ := h u hu y
  refine ⟨v, WithLp.toLp 2 (fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), c i), ?_⟩
  rw [hy]
  congr 1
  have key : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), c i) • N j t u =
      ∑ i ∈ Finset.univ.filter (fun i => f i = j), c i • N₀ i t u := by
    intro j
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.1 hi).2, hf]
  rw [Finset.sum_congr rfl fun j _ => key j]
  exact (Finset.sum_fiberwise Finset.univ f fun i => c i • N₀ i t u).symm

end PerturbationSpan
open PerturbationSpan

theorem genericPath_regular [Fact ExistsConcreteRealization] [Fact BaseRegularity] [Fact SolutionCompactness] [Fact FiniteRegularListCorrespondence] [Fact PerturbationRepresentable]
    [Fact PerturbationsSpanCokernel] [Fact ExistsFiniteSpanningPerturbations] [Fact GenericPerturbedZerosRegular] : AePerturbationPathRegular := by
  intro t₀ t'
  obtain ⟨Rc, hRc2, hC⟩ := (Fact.out : SolutionCompactness) t₀ t'
  obtain ⟨Rs, hRs2, hS⟩ := (Fact.out : PerturbationsSpanCokernel) t₀ t'
  refine ⟨max Rc Rs, le_trans hRc2 (le_max_left _ _), ?_⟩
  intro D hD h0 h1 s hs R₁ hR₁
  subst h0 h1
  have hRc : Rc ≤ R₁ := le_trans (le_max_left _ _) hR₁
  have hRs : Rs ≤ R₁ := le_trans (le_max_right _ _) hR₁
  have h2 : (2 : ℝ) ≤ R₁ := le_trans hRc2 hRc
  obtain ⟨𝒮, h𝒮⟩ := (Fact.out : ExistsConcreteRealization) D hD
  have hG : ScaledGaugeSliceSystem.IsAdmissible 𝒮 := (Fact.out : BaseRegularity) D hD 𝒮 h𝒮
  obtain ⟨-, hCs, hCR⟩ := hC D hD 𝒮 h𝒮 rfl rfl
  let α := {e : ℂ → BoundedPolynomialMap // AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) e}
  have hP : ∀ a : α, ∃ N DN, D.RepresentsPerturbation a.1 N DN ∧ ScaledGaugeSliceSystem.IsEquivariantPerturbation 𝒮 N DN := fun a =>
    (Fact.out : PerturbationRepresentable) D hD 𝒮 h𝒮 R₁ (R₁ + 1) a.1 h2 a.2
  choose N DN hRep hPS using hP
  obtain ⟨n₀, a, hSpan⟩ := (Fact.out : ExistsFiniteSpanningPerturbations) _ _ _ _ _ _ 𝒮 hG s hs (hCs s) α N DN hPS
    (fun u hu y hy hN => hS D hD 𝒮 h𝒮 rfl rfl R₁ hRs s u y hu hy fun e N' DN' he hR' => by
      rw [← perturbation_eq_of_representsPerturbation (hRep ⟨e, he⟩) hR' s u]; exact hN ⟨e, he⟩)
  refine ⟨n₀, fun i => (a i).1, fun i => (a i).2, ?_⟩
  intro n e he hsub
  choose f hf using hsub
  let N' : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry := fun j => N ⟨e j, he j⟩
  let DN' : Fin n → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry := fun j => DN ⟨e j, he j⟩
  obtain ⟨ε, hε, hData, hZ⟩ := hCR R₁ hRc (R₁ + 1) n e N' DN' he (fun j => hRep ⟨e j, he j⟩)
  have hSpan' : ScaledGaugeSliceSystem.PerturbationsSpanCokernel 𝒮 N' s := perturbationsSpanCokernel_mono 𝒮 _ N' s f
    (fun i => by
      show N ⟨e (f i), he (f i)⟩ = N (a i)
      congr 1
      exact Subtype.ext (hf i)) hSpan
  obtain ⟨ε', hε', hgen⟩ := (Fact.out : GenericPerturbedZerosRegular) _ _ _ _ _ _ 𝒮 hG s hs n N' DN' (D.spinorBoundDomain R₁) ε
    (hData s) hSpan'
  refine ⟨min ε ε', lt_min hε hε', hgen.mono fun l hl hlt => ?_⟩
  obtain ⟨m, u, hu⟩ := hl (lt_of_lt_of_le hlt (min_le_right _ _))
  obtain ⟨hZl, hW⟩ := hZ s l (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨c, hc⟩ := ((Fact.out : FiniteRegularListCorrespondence) D hD 𝒮 h𝒮 R₁ h2 (R₁ + 1) n e N' DN' he (fun j => hRep ⟨e j, he j⟩)
    s l hZl hW m).1 ⟨u, hu⟩
  exact ⟨m, c, hc⟩

instance instFactGenericPerturbationRegular
    [Fact ExistsConcreteRealization] [Fact BaseRegularity] [Fact SolutionCompactness] [Fact FiniteRegularListCorrespondence] [Fact PerturbationRepresentable]
    [Fact PerturbationsSpanCokernel] [Fact ExistsFiniteSpanningPerturbations] [Fact GenericPerturbedZerosRegular] : Fact AePerturbationPathRegular := ⟨genericPath_regular⟩

end MonopoleEquations
