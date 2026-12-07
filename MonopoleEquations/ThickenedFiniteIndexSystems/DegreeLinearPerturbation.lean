import MonopoleEquations.ThickenedFiniteIndexSystems.SameGermAlongZeros
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem
namespace DegreeElementaryProperties
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

lemma hasDegree_zero_of_zeroSetOn_eq_empty [Fact OperationsPreserveAdmissibility] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (h : 𝒢.zeroSetOn {t} = ∅) : 𝒢.HasDegree R t 0 := by
  have hS := (Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hG.isAdmissible
  have hβ : ContDiff ℝ ∞ (fun s : ℝ => t + s) := contDiff_const.add contDiff_id
  obtain ⟨hVr, hAr, hOr, hTr⟩ := hS.2.2.2.1 _ hβ
  have hSr := (Fact.out : OperationsPreserveAdmissibility) X Y L L' G _ hVr
  have hO : (𝒢.reparametrize fun s : ℝ => t + s).IsOpenInvariant ∅ := ⟨isOpen_empty, fun _ _ _ h => h.elim⟩
  obtain ⟨hV', hA', hO'⟩ := hSr.2.1 ∅ hO
  have hsurj : Function.Surjective (fun s : ℝ => t + s) := fun y => ⟨y - t, by ring⟩
  have hnone : ∀ z, z ∉ ((𝒢.reparametrize fun s : ℝ => t + s).restrictDomain ∅).domain := fun z hz => hz.2
  refine ⟨(𝒢.reparametrize fun s : ℝ => t + s).restrictDomain ∅, fun s => R (t + s),
    ⟨hV', hA' (hAr hG.cutoffPerturbable), hO' 0 _ (hOr 0 R hG.invariantOrientation)⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl, rfl, rfl, rfl, fun g => (hTr hsurj g).symm, ?_, ?_⟩
    · show 𝒢.action t = 𝒢.action (t + 0); rw [add_zero]
    · show R t = R (t + 0); rw [add_zero]
    · refine ⟨∅, isOpen_empty, fun _ _ h => h.elim, fun _ h => h.elim, fun x hx => ?_,
        fun x hx => (hnone _ hx.1).elim⟩
      have : (t, x) ∈ 𝒢.zeroSetOn {t} := ⟨hx, rfl⟩
      rw [h] at this; exact this.elim
  · rw [orbitZeroSetOn_eq_empty_of_domain_empty _ hnone]; exact isCompact_empty
  · exact ⟨by rw [orbitZeroSetOn_eq_empty_of_domain_empty _ hnone]; exact finite_empty, fun x hx => (hnone _ hx.1).elim⟩
  · exact signedZeroCount_eq_zero_of_orbitZeroSetOn_eq_empty _ _ _ (orbitZeroSetOn_eq_empty_of_domain_empty _ hnone _)

lemma isOrientedIndexZero_linearPerturbationAt_and_hasSameGerm [Fact OperationsPreserveAdmissibility] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (σ : X → Y) (O : Set X) (hO : IsOpen O)
    (hinv : ∀ x g, x ∈ O → 𝒢.action t g x ∈ O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain)
    (hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) (hsm : ContDiffOn ℝ ∞ σ O)
    (heq : ∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) (hc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x))
    (hne : O.Nonempty) : (𝒢.linearPerturbationAt t σ O).IsOrientedIndexZero (fun _ => R t) ∧
      ∀ s, (∀ x ∈ O, s • σ x = 0) → 𝒢.HasSameGermAlongZeros R t (𝒢.linearPerturbationAt t σ O) (fun _ => R t) s := by
  have hS := (Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hG.isAdmissible
  obtain ⟨hV, hA, hOr, hT⟩ := hS.2.2.2.2 t σ O hO hinv hΩ hsm heq hc
  refine ⟨⟨hV, hA hG.cutoffPerturbable, hOr 0 R hG.invariantOrientation⟩, fun s hs => ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun g => (hT hne g).symm, rfl, ?_⟩
  refine ⟨O, hO, hinv, fun x hx => ⟨hΩ x hx, ⟨mem_univ _, hx⟩, ?_, rfl⟩, hZ, fun x hx => hx.1.2⟩
  show 𝒢.fieldEquation t x = 𝒢.fieldEquation t x + s • σ x
  rw [hs x hx, add_zero]

lemma hasDegree_signedZeroCount_linearPerturbationAt [Fact OperationsPreserveAdmissibility] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (hG : 𝒢.IsOrientedIndexZero R) (t : ℝ) (σ : X → Y) (O : Set X) (hO : IsOpen O)
    (hinv : ∀ x g, x ∈ O → 𝒢.action t g x ∈ O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain)
    (hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) (hsm : ContDiffOn ℝ ∞ σ O)
    (heq : ∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) (hc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x))
    (hK : IsCompact ((𝒢.linearPerturbationAt t σ O).orbitZeroSetOn (Icc 0 1))) (hr : (𝒢.linearPerturbationAt t σ O).IsRegularAt 1) :
    𝒢.HasDegree R t ((𝒢.linearPerturbationAt t σ O).signedZeroCount (fun _ => R t) 1) := by
  rcases O.eq_empty_or_nonempty with hemp | hne
  · subst hemp
    have hnone : ∀ z, z ∉ (𝒢.linearPerturbationAt t σ ∅).domain := fun z hz => hz.2
    rw [signedZeroCount_eq_zero_of_orbitZeroSetOn_eq_empty _ _ _ (orbitZeroSetOn_eq_empty_of_domain_empty _ hnone _)]
    refine hasDegree_zero_of_zeroSetOn_eq_empty 𝒢 R hG t (Set.eq_empty_of_forall_notMem fun z hz => ?_)
    have h1 : z.1 = t := hz.2
    have h2 := hZ z.2 (by rw [← h1]; exact hz.1)
    exact h2
  · obtain ⟨hGf, hM⟩ := isOrientedIndexZero_linearPerturbationAt_and_hasSameGerm 𝒢 R hG t σ O hO hinv hΩ hZ hsm heq hc hne
    exact ⟨_, _, hGf, hM 0 (fun x _ => zero_smul _ _), hK, hr, rfl⟩

lemma isCompact_orbitZeroSetOn_linearPerturbationAt_zero [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (t : ℝ) (O : Set X)
    (hVf : (𝒢.linearPerturbationAt t 0 O).IsAdmissible) (hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) (hΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain)
    (hc : IsCompact (𝒢.orbitZeroSetOn {t})) : IsCompact ((𝒢.linearPerturbationAt t 0 O).orbitZeroSetOn (Icc 0 1)) := by
  have hW := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).1
  have hWf := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G _ hVf).1
  obtain ⟨K, hK, hKZ, hKg⟩ :=
    ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hW {t} isCompact_singleton).1.1 hc
  refine ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G _ hWf (Icc 0 1) isCompact_Icc).1.2
    ⟨Icc 0 1 ×ˢ (Prod.snd '' K), isCompact_Icc.prod (hK.image continuous_snd), ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨hs, ⟨t', x'⟩, hk, rfl⟩
    obtain ⟨⟨hΩ', hF⟩, ht'⟩ := hKZ hk
    have ht : t' = t := ht'
    subst ht
    refine ⟨⟨⟨mem_univ _, hZ _ ⟨hΩ', hF⟩⟩, ?_⟩, hs⟩
    show 𝒢.fieldEquation t' x' + s • (0 : X → Y) x' = 0
    simpa using hF
  · rintro ⟨s, x⟩ hz
    have hx : x ∈ O := hz.1.1.2
    have hF : 𝒢.fieldEquation t x + s • (0 : X → Y) x = 0 := hz.1.2
    obtain ⟨g, hg⟩ := hKg (t, x) ⟨⟨hΩ x hx, by simpa using hF⟩, rfl⟩
    exact ⟨g, hz.2, _, hg, rfl⟩

end DegreeElementaryProperties
end MonopoleEquations
