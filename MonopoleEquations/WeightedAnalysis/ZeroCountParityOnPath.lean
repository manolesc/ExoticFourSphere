import MonopoleEquations.WeightedAnalysis.PerturbedZeroDegreeCount
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedZeroDegree
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

theorem exists_hasDegree_intCast_eq_card [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined] [Fact PerturbationExtendsToCompletion] [Fact SliceCompletionGaugeFixing]
    [Fact RegularZerosCorrespond] [Fact SignedZeroCountEqSumSigns] (hV : 𝒮.IsWellPosed) (hirr : ∀ t u, 𝒮.IsIrreducible t u)
    {J : Set ℝ} (hJ : IsOpen J) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hRe : 𝒮.IsLevelCompletion 7 J 𝒢 val)
    (R : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] (𝒮.equationScale.CompletedLevel 7 × 𝒮.sliceScale.CompletedLevel 7) × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R)
    (hind : ∀ t x, index (𝒢.deformationOperator t x) = 0) [SecondCountableTopology (𝒮.configScale.CompletedLevel (7 + 1))]
    (t : ℝ) (htJ : t ∈ J) {n : ℕ} (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY)
    (O : Set SX) (ε : ℝ) (hD : 𝒮.IsAdmissiblePerturbationData N DN O t ε) (l : RealCoordinateSpace n) (hl : ‖l‖ < ε) (m : ℕ) (u : Fin m → SX)
    (hu : 𝒮.IsRegularZeroEnumeration N DN O t l m u) : ∃ c : ℤ, 𝒢.HasDegree R t c ∧ (c : ZMod 2) = m := by
  have hGV := hG.isAdmissible
  have hNP := (Fact.out : PerturbationExtendsToCompletion) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hRe hJ
  have hdom := hNP.2 O hD.isInvariantOpenDomain
  have hObI : 𝒢.IsOpenInvariant (𝒢.domain ∩ 𝒮.completedDomain O) :=
    ⟨hGV.isOpen_domain.inter hdom.1.1, fun t x g h => ⟨hGV.act_mem_domain _ _ _ h.1, hdom.1.2 _ _ _ h.2⟩⟩
  have hPb : ∀ j, 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ 𝒮.completedDomain O) (𝒮.completedPerturbation (N j)) := fun j => by
    have h := (hNP.1 (N j) (DN j) (hD.perturbation_admissible j)).1
    exact ⟨h.contDiffOn.mono (subset_univ _), fun t x g _ => h.apply_action_eq t x g trivial,
      fun t x _ => h.isFiniteRankLimit_fderiv t x trivial⟩
  obtain ⟨hOto, hOtinv, hσs, hσe, hσc⟩ := RegularPerturbationExistence.isOpen_and_equivariant_neg_sum_smul_perturbation 𝒢 (fun j => 𝒮.completedPerturbation (N j))
    (𝒢.domain ∩ 𝒮.completedDomain O) hObI hPb t l {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O} (fun x => Iff.rfl)
    (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x) rfl
  have hZO : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O} := by
    intro x hx
    obtain ⟨γ, w, hγ, hF, -⟩ := ((Fact.out : SliceCompletionGaugeFixing) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hRe).2 (t, x) hx
    have hγ' : 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (7 + 1) w := hγ
    have h1 : (t, 𝒮.configScale.toCompletedLevel (7 + 1) w) ∈ 𝒮.completedDomain O := (hdom.2 t w).mpr (hD.mem_of_equation_eq_zero w hF)
    have h2 := hdom.1.2 t _ γ⁻¹ h1
    have h3 : 𝒢.action t γ⁻¹ (𝒮.configScale.toCompletedLevel (7 + 1) w) = x := by
      rw [← hγ', ← hGV.act_mul, inv_mul_cancel, hGV.act_one]
    exact ⟨hx.1, h3 ▸ h2⟩
  have hfr := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ 𝒢 hGV).2.2.2.2 t _ _ hOto hOtinv (fun x hx => hx.1)
    hσs hσe hσc
  have hfG : (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).IsOrientedIndexZero (fun _ => R t) :=
    ⟨hfr.1, hfr.2.1 hG.cutoffPerturbable, hfr.2.2.1 0 R hG.invariantOrientation⟩
  have hFs : ∀ (s : ℝ) x, (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).fieldEquation s x = (𝒮.perturbedSystem N O 𝒢 (s • l)).fieldEquation t x := by
    intro s x
    simp only [ParametrizedGaugeSystem.linearPerturbationAt, ScaledGaugeSliceSystem.perturbedSystem, ParametrizedGaugeSystem.withFieldEquation, PiLp.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_neg, sub_eq_add_neg]
  have hZs : ∀ s x, (s, x) ∈ (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).zeroSet ↔ (t, x) ∈ (𝒮.perturbedSystem N O 𝒢 (s • l)).zeroSet := by
    intro s x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.2, (hFs s x).symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨trivial, h1⟩, (hFs s x).trans h2⟩
  have hfW := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ _ hfr.1).1
  have hcpt : IsCompact ((𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).orbitZeroSetOn (Icc 0 1)) := by
    refine (((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ _ _ hfW (Icc 0 1) isCompact_Icc).2 inferInstance).1 ?_
    intro z hz
    obtain ⟨s₀, hs₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (z n).1)
      (fun n => (hz n).2)
    have hseq := (Fact.out : PerturbedZeroSeqCompact) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hRe hJ n N DN O hD.perturbation_admissible hD.isInvariantOpenDomain hirr
      {t} ε (singleton_subset_iff.mpr htJ) hD.isPerturbedZeroCompact (fun _ => t) (fun i => (z (ψ i)).1 • l)
      (fun i => (z (ψ i)).2) t (s₀ • l) ?_ (mem_singleton t) tendsto_const_nhds (hlim.smul_const l)
    · obtain ⟨φ, γ, x₀, hφ, hx₀, hconv⟩ := hseq
      refine ⟨ψ ∘ φ, γ, (s₀, x₀), ⟨(hZs s₀ x₀).mpr hx₀, hs₀⟩, hψ.comp hφ, ?_⟩
      exact (hlim.comp hφ.tendsto_atTop).prodMk_nhds hconv
    · intro i
      have hzi := hz (ψ i)
      refine ⟨mem_singleton t, ?_, (hZs _ _).mp hzi.1⟩
      rw [norm_smul]
      have h0 : (z (ψ i)).1 ∈ Icc (0 : ℝ) 1 := hzi.2
      have h1 : ‖(z (ψ i)).1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0.1, h0.2]
      calc ‖(z (ψ i)).1‖ * ‖l‖ ≤ 1 * ‖l‖ := by gcongr
        _ < ε := by rw [one_mul]; exact hl
  have hB := ((Fact.out : RegularZerosCorrespond) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hRe hJ n N DN O hD.perturbation_admissible hD.isInvariantOpenDomain hirr t htJ
    (hind t) l).2 m u hu
  have hF1 : (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).fieldEquation 1 = (𝒮.perturbedSystem N O 𝒢 l).fieldEquation t := by
    funext x; rw [hFs, one_smul]
  have hDF1 : ∀ x, (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).linearizedEquation 1 x = (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t x := fun x => by
    unfold ParametrizedGaugeSystem.linearizedEquation; rw [hF1]
  have hZ1 : ∀ x, (1, x) ∈ (𝒢.linearPerturbationAt t (fun x => -∑ j, l j • 𝒮.completedPerturbation (N j) t x)
      {x | (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O}).zeroSet ↔ (t, x) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet := fun x => by
    have h := hZs 1 x; rwa [one_smul] at h
  have hCS := ((Fact.out : SignedZeroCountEqSumSigns) _ _ _ _ _ _ (fun _ => R t) hfG 1).2 m
    (fun i => 𝒮.configScale.toCompletedLevel (7 + 1) (u i)) (fun i => ⟨(hZ1 _).mpr (hB.1 i).1, by rw [hDF1]; exact (hB.1 i).2⟩)
    (fun i j g h => hB.2.1 i j g h) (fun y hy => hB.2.2 y ((hZ1 y).mp hy))
  have hdeg := ((Fact.out : DegreeWellDefined) _ _ _ _ _ 𝒢 R hG t).2.2.2.2.2 _ _ hOto hOtinv (fun x hx => hx.1)
    hZO hσs hσe hσc hcpt hCS.1
  refine ⟨_, hdeg, ?_⟩
  rw [hCS.2]
  exact intCast_sum_relativeSign_eq_card m _ _

end PerturbedZeroDegree

theorem zeroCountParityConstantOnPath_holds [Fact ExistsOrientedCompletion] [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined]
    [Fact PerturbationExtendsToCompletion] [Fact SliceCompletionGaugeFixing] [Fact RegularZerosCorrespond] [Fact SignedZeroCountEqSumSigns] : ZeroCountParityConstantOnPath := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hG0 hC0
  obtain ⟨hV, hsc, G, _, 𝒢, val, R, hRe, hG, hind⟩ := (Fact.out : ExistsOrientedCompletion) _ _ _ _ _ _ 𝒮 hG0
  have := hsc
  have hC : 𝒮.IsPerturbedZeroCompact (n := 0) (fun _ _ _ => 0) univ (Icc 0 1) 1 := hC0
  have hJ : IsOpen (Ioo (-1 : ℝ) 2) := isOpen_Ioo
  have hIJ : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hDB := fun t => (Fact.out : DegreeWellDefined) _ _ _ _ _ 𝒢 R hG t
  classical
  refine ⟨fun t => if h : ∃ c, 𝒢.HasDegree R t c then h.choose else 0, ?_, ?_⟩
  · have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hc0 : IsCompact (𝒢.orbitZeroSetOn {0}) := PerturbedZeroDegree.isCompact_orbitZeroSetOn 𝒮 hV hG0.isIrreducible hJ 𝒢 val hRe hG.isAdmissible {0}
      isCompact_singleton (singleton_subset_iff.mpr (hIJ h0I))
      (PerturbedZeroDegree.isPerturbedZeroCompact_mono 𝒮 hC (singleton_subset_iff.mpr h0I))
    have hcI : IsCompact (𝒢.orbitZeroSetOn (uIcc 0 1)) := by
      rw [uIcc_of_le zero_le_one]
      exact PerturbedZeroDegree.isCompact_orbitZeroSetOn 𝒮 hV hG0.isIrreducible hJ 𝒢 val hRe hG.isAdmissible _ isCompact_Icc hIJ hC
    have h0 : ∃ c, 𝒢.HasDegree R 0 c := ((hDB 0).2.2.2.1).mp hc0
    have h01 := (hDB 0).2.2.2.2.1 1 _ hcI h0.choose_spec
    have h1 : ∃ c, 𝒢.HasDegree R 1 c := ⟨_, h01⟩
    simp only [dif_pos h0, dif_pos h1]
    exact (hDB 1).2.2.1 _ _ h01 h1.choose_spec
  · intro t ht n N DN O ε hD l hl m u hu
    obtain ⟨c, hc, hcm⟩ := PerturbedZeroDegree.exists_hasDegree_intCast_eq_card 𝒮 hV hG0.isIrreducible hJ 𝒢 val hRe R hG hind t (hIJ ht) N DN O ε hD
      l hl m u hu
    have h : ∃ c, 𝒢.HasDegree R t c := ⟨c, hc⟩
    simp only [dif_pos h]
    rw [(hDB t).2.2.1 _ _ h.choose_spec hc, hcm]

instance instFactZeroCountParityConstantOnPath
    [Fact ExistsOrientedCompletion] [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] [Fact DegreeWellDefined] [Fact PerturbationExtendsToCompletion]
    [Fact SliceCompletionGaugeFixing] [Fact RegularZerosCorrespond] [Fact SignedZeroCountEqSumSigns] : Fact ZeroCountParityConstantOnPath := ⟨zeroCountParityConstantOnPath_holds⟩

end MonopoleEquations
