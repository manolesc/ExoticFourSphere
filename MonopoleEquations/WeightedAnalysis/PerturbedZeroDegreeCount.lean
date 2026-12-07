import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedZeroDegree
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

theorem completedDomain_univ : 𝒮.completedDomain univ = univ := by
  ext z
  simp only [ScaledGaugeSliceSystem.completedDomain, mem_ofPred_eq, mem_univ, implies_true, and_true, iff_true]
  exact ⟨1, one_pos⟩

theorem perturbedSystem_fin_zero {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G)
    (N : Fin 0 → ℝ → SX → SY) (l : RealCoordinateSpace 0) : 𝒮.perturbedSystem N univ 𝒢 l = 𝒢 := by
  have hF : (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • 𝒮.completedPerturbation (N j) t x) = 𝒢.fieldEquation := by
    funext t x; simp
  simp only [ScaledGaugeSliceSystem.perturbedSystem, hF, completedDomain_univ, inter_univ, ParametrizedGaugeSystem.withFieldEquation]

theorem isInvariantOpenDomain_univ : 𝒮.IsInvariantOpenDomain univ :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩⟩

theorem isPerturbedZeroCompact_mono {n : ℕ} {N : Fin n → ℝ → SX → SY} {O : Set SX} {S S' : Set ℝ} {ε : ℝ}
    (h : 𝒮.IsPerturbedZeroCompact N O S ε) (hs : S' ⊆ S) : 𝒮.IsPerturbedZeroCompact N O S' ε := by
  obtain ⟨δ, hδ, hm⟩ := h.exists_uniform_ball_subset
  exact ⟨⟨δ, hδ, fun t ht => hm t (hs ht)⟩, fun t l u hh => h.exists_subseq_gaugeAct_bounded t l u fun i => ⟨hs (hh i).1, (hh i).2⟩⟩

theorem intCast_compactPerturbationSign_eq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    ((compactPerturbationSign T : ℤ) : ZMod 2) = 1 := by
  unfold compactPerturbationSign
  split_ifs
  · simp
  · simp only [Int.cast_neg, Int.cast_one]; decide

theorem intCast_sum_relativeSign_eq_card {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (S : Fin m → E →L[ℝ] F) (T : Fin m → E →L[ℝ] F) :
    (((∑ i, relativeSign (S i) (T i) : ℤ)) : ZMod 2) = m := by
  push_cast
  simp only [relativeSign, intCast_compactPerturbationSign_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem isCompact_orbitZeroSetOn [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] (hV : 𝒮.IsWellPosed) (hirr : ∀ t u, 𝒮.IsIrreducible t u)
    {J : Set ℝ} (hJ : IsOpen J) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hRe : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hGV : 𝒢.IsAdmissible)
    [SecondCountableTopology (𝒮.configScale.CompletedLevel (7 + 1))] (S : Set ℝ) (hS : IsCompact S) (hSJ : S ⊆ J)
    (hC : 𝒮.IsPerturbedZeroCompact (n := 0) (fun _ _ _ => 0) univ S 1) : IsCompact (𝒢.orbitZeroSetOn S) := by
  have hW := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ 𝒢 hGV).1
  refine (((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ _ 𝒢 hW S hS).2 inferInstance).1 ?_
  intro z hz
  obtain ⟨t₀, ht₀, ψ, hψ, hlim⟩ := hS.tendsto_subseq (x := fun n => (z n).1) (fun n => (hz n).2)
  have hseq := (Fact.out : PerturbedZeroSeqCompact) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hRe hJ 0 (fun _ _ _ => 0)
    (fun _ _ _ => 0) univ (fun j => j.elim0) (isInvariantOpenDomain_univ 𝒮) hirr S 1 hSJ hC
    (fun i => (z (ψ i)).1) (fun _ => 0) (fun i => (z (ψ i)).2) t₀ 0 ?_ ht₀ hlim tendsto_const_nhds
  · obtain ⟨φ, γ, x₀, hφ, hx₀, hconv⟩ := hseq
    rw [perturbedSystem_fin_zero] at hx₀
    refine ⟨ψ ∘ φ, γ, (t₀, x₀), ⟨hx₀, ht₀⟩, hψ.comp hφ, ?_⟩
    exact (hlim.comp hφ.tendsto_atTop).prodMk_nhds hconv
  · intro i
    refine ⟨(hz _).2, by simp, ?_⟩
    rw [perturbedSystem_fin_zero]
    exact (hz _).1

end PerturbedZeroDegree
end MonopoleEquations
