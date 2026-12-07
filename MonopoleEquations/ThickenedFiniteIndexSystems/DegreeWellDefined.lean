import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeLinearPerturbation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem
namespace DegreeElementaryProperties
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

lemma hasDegree_signedZeroCount_of_isRegularAt [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact SameGermAlongZerosInvariance] (𝒢 : ParametrizedGaugeSystem X Y L L' G)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (hr : 𝒢.IsRegularAt t) :
    𝒢.HasDegree R t (𝒢.signedZeroCount R t) := by
  set O : Set X := {x | (t, x) ∈ 𝒢.domain}
  rcases O.eq_empty_or_nonempty with hemp | hne
  · have hZ : 𝒢.zeroSetOn {t} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
      have h1 : z.1 = t := hz.2
      have : z.2 ∈ O := by show (t, z.2) ∈ 𝒢.domain; rw [← h1]; exact hz.1.1
      rw [hemp] at this; exact this
    rw [signedZeroCount_eq_zero_of_orbitZeroSetOn_eq_empty _ _ _ (orbitZeroSetOn_eq_empty_of_zeroSetOn_eq_empty _ _ hZ)]
    exact hasDegree_zero_of_zeroSetOn_eq_empty 𝒢 R hG t hZ
  · have hO : IsOpen O := hG.isAdmissible.isOpen_domain.preimage (Continuous.prodMk_right t)
    have hinv : ∀ x g, x ∈ O → 𝒢.action t g x ∈ O := fun x g hx => hG.isAdmissible.act_mem_domain t x g hx
    have hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain := fun x hx => hx
    have hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O := fun x hx => hx.1
    have hsm : ContDiffOn ℝ ∞ (0 : X → Y) O := contDiff_zero_fun.contDiffOn
    have heq : ∀ x g, x ∈ O → (0 : X → Y) (𝒢.action t g x) = 𝒢.equationAction g ((0 : X → Y) x) := by
      intro x g _; simp
    have hc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ (0 : X → Y) x) := by
      intro x _
      have : fderiv ℝ (0 : X → Y) x = 0 := fderiv_const_apply (0 : Y)
      rw [this]; exact isFiniteRankLimit_zero
    obtain ⟨hGf, hM⟩ := isOrientedIndexZero_linearPerturbationAt_and_hasSameGerm 𝒢 R hG t 0 O hO hinv hΩ hZ hsm heq hc hne
    have hM1 := hM 1 (fun x _ => by simp)
    obtain ⟨hr1, hc1⟩ := isRegularAt_and_signedZeroCount_eq_of_hasSameGermAlongZeros hG.isAdmissible hGf.isAdmissible hM1 hr
    have hK := isCompact_orbitZeroSetOn_linearPerturbationAt_zero 𝒢 hG.isAdmissible t O hGf.isAdmissible hZ hΩ (hr.1.isCompact)
    rw [← hc1]
    exact hasDegree_signedZeroCount_linearPerturbationAt 𝒢 R hG t 0 O hO hinv hΩ hZ hsm heq hc hK hr1

lemma hasDegree_unique [Fact SameGermAlongZerosInvariance] [Fact CobordismConcatenation] [Fact AffineReparametrizationCompact] [Fact SignedZeroCountCobordismInvariant]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (m n : ℤ)
    (hm : 𝒢.HasDegree R t m) (hn : 𝒢.HasDegree R t n) : m = n := by
  obtain ⟨𝒢₁, R₁, hG₁, hM₁, hK₁, hr₁, hc₁⟩ := hm
  obtain ⟨𝒢₂, R₂, hG₂, hM₂, hK₂, hr₂, hc₂⟩ := hn
  have hK₁' : IsCompact (𝒢₁.orbitZeroSetOn (uIcc 1 0)) := by rwa [uIcc_of_ge zero_le_one]
  obtain ⟨hGr, hKr, hMr⟩ := (Fact.out : AffineReparametrizationCompact) X Y L L' G 𝒢₁ R₁ hG₁ 1 0 one_ne_zero hK₁'
  have hMr1 := hMr 1
  have hMr0 := hMr 0
  rw [show (1:ℝ) + 1 * (0 - 1) = 0 by norm_num] at hMr1
  rw [show (1:ℝ) + 0 * (0 - 1) = 1 by norm_num] at hMr0
  have h1 := hasSameGermAlongZeros_symm hG₁.isAdmissible hGr.isAdmissible hMr1
  have h2 := hasSameGermAlongZeros_trans hGr.isAdmissible hG₁.isAdmissible h1 (hasSameGermAlongZeros_symm hG.isAdmissible hG₁.isAdmissible hM₁)
  have h3 := hasSameGermAlongZeros_trans hGr.isAdmissible hG.isAdmissible h2 hM₂
  obtain ⟨𝒢₃, R₃, hG₃, hM30, hM31, hK₃⟩ :=
    (Fact.out : CobordismConcatenation) X Y L L' G _ _ hGr 𝒢₂ R₂ hG₂ h3 hKr hK₂
  have h4 := hasSameGermAlongZeros_trans hG₁.isAdmissible hGr.isAdmissible hMr0 hM30
  obtain ⟨hr30, hc30⟩ := isRegularAt_and_signedZeroCount_eq_of_hasSameGermAlongZeros hG₁.isAdmissible hG₃.isAdmissible h4 hr₁
  obtain ⟨hr31, hc31⟩ := isRegularAt_and_signedZeroCount_eq_of_hasSameGermAlongZeros hG₂.isAdmissible hG₃.isAdmissible hM31 hr₂
  have := (Fact.out : SignedZeroCountCobordismInvariant) X Y L L' G 𝒢₃ R₃ hG₃ hK₃ hr30 hr31
  rw [← hc₁, ← hc₂, ← hc30, ← hc31, this]

lemma hasDegree_of_isCompact_orbitZeroSetOn_uIcc [Fact SameGermAlongZerosInvariance] [Fact CobordismConcatenation] [Fact AffineReparametrizationCompact]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R) (t t' : ℝ) (n : ℤ)
    (hK : IsCompact (𝒢.orbitZeroSetOn (uIcc t t'))) (hn : 𝒢.HasDegree R t n) : 𝒢.HasDegree R t' n := by
  rcases eq_or_ne t' t with rfl | hne
  · exact hn
  obtain ⟨𝒢₁, R₁, hG₁, hM₁, hK₁, hr₁, hc₁⟩ := hn
  rw [uIcc_comm] at hK
  obtain ⟨hGr, hKr, hMr⟩ := (Fact.out : AffineReparametrizationCompact) X Y L L' G 𝒢 R hG t' t hne hK
  have hMr1 := hMr 1
  have hMr0 := hMr 0
  rw [show t' + 1 * (t - t') = t by ring] at hMr1
  rw [show t' + 0 * (t - t') = t' by ring] at hMr0
  have h1 := hasSameGermAlongZeros_trans hGr.isAdmissible hG.isAdmissible (hasSameGermAlongZeros_symm hG.isAdmissible hGr.isAdmissible hMr1) hM₁
  obtain ⟨𝒢₃, R₃, hG₃, hM30, hM31, hK₃⟩ :=
    (Fact.out : CobordismConcatenation) X Y L L' G _ _ hGr 𝒢₁ R₁ hG₁ h1 hKr hK₁
  obtain ⟨hr31, hc31⟩ := isRegularAt_and_signedZeroCount_eq_of_hasSameGermAlongZeros hG₁.isAdmissible hG₃.isAdmissible hM31 hr₁
  exact ⟨𝒢₃, R₃, hG₃, hasSameGermAlongZeros_trans hG.isAdmissible hGr.isAdmissible hMr0 hM30, hK₃, hr31, hc31.trans hc₁⟩

lemma isCompact_orbitZeroSetOn_of_hasDegree [Fact SameGermAlongZerosInvariance] [Fact OrbitMapOpenSeparated] (𝒢 : ParametrizedGaugeSystem X Y L L' G)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (n : ℤ) (hn : 𝒢.HasDegree R t n) :
    IsCompact (𝒢.orbitZeroSetOn {t}) := by
  obtain ⟨𝒢₁, R₁, hG₁, hM₁, hK₁, -, -⟩ := hn
  have h0 : IsCompact (𝒢₁.orbitZeroSetOn {0}) := isCompact_orbitZeroSetOn_of_subset 𝒢₁ hG₁.isAdmissible hK₁ isClosed_singleton
    (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)
  exact isCompact_orbitZeroSetOn_of_hasSameGermAlongZeros hG₁.isAdmissible hG.isAdmissible (hasSameGermAlongZeros_symm hG.isAdmissible hG₁.isAdmissible hM₁) h0

end DegreeElementaryProperties

open DegreeElementaryProperties in
theorem degreeWellDefined_holds [Fact SignedZeroCountCobordismInvariant] [Fact SameGermAlongZerosInvariance] [Fact CobordismConcatenation] [Fact AffineReparametrizationCompact] [Fact ExistsRegularLinearPerturbation]
    [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OrbitMapOpenSeparated] : DegreeWellDefined := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hG t
  refine ⟨hasDegree_signedZeroCount_of_isRegularAt 𝒢 R hG t, hasDegree_zero_of_zeroSetOn_eq_empty 𝒢 R hG t, hasDegree_unique 𝒢 R hG t,
    ⟨fun hc => ?_, fun ⟨n, hn⟩ => isCompact_orbitZeroSetOn_of_hasDegree 𝒢 R hG t n hn⟩,
    fun t' n hK hn => hasDegree_of_isCompact_orbitZeroSetOn_uIcc 𝒢 R hG t t' n hK hn,
    fun σ O hO hinv hΩ hZ hsm heq hc hK hr => hasDegree_signedZeroCount_linearPerturbationAt 𝒢 R hG t σ O hO hinv hΩ hZ hsm heq hc hK hr⟩
  obtain ⟨σ, O, hO, hinv, hΩ, hZ, hsm, heq, hc', hK, hr⟩ := (Fact.out : ExistsRegularLinearPerturbation) X Y L L' G 𝒢 R hG t hc
  exact ⟨_, hasDegree_signedZeroCount_linearPerturbationAt 𝒢 R hG t σ O hO hinv hΩ hZ hsm heq hc' hK hr⟩

instance instFactDegreeHomotopyInvariant
    [Fact SignedZeroCountCobordismInvariant] [Fact SameGermAlongZerosInvariance] [Fact CobordismConcatenation] [Fact AffineReparametrizationCompact] [Fact ExistsRegularLinearPerturbation]
    [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OrbitMapOpenSeparated] : Fact DegreeWellDefined := ⟨degreeWellDefined_holds⟩

end MonopoleEquations
