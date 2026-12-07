import MonopoleEquations.WeightedAnalysis.PerturbedSystemIndexZero
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedSystemRegularity
open ParametrizedGaugeSystem ScaledGaugeSliceSystem

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) {J : Set ℝ} {G : Type} [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
  {n : ℕ} (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX)

theorem perturbedSystem_regular_of_enumeration [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact PerturbationExtendsToCompletion]
    [Fact PerturbedZeroSmoothModGauge] [Fact PerturbedDeformationKernelSmooth] [Fact OperationsPreserveAdmissibility] [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]
    (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J) (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j))
    (hO : 𝒮.IsInvariantOpenDomain O) (hIrr : ∀ t u, 𝒮.IsIrreducible t u) (t : ℝ) (ht : t ∈ J) (hind : ∀ x, index (𝒢.deformationOperator t x) = 0)
    (l : RealCoordinateSpace n) (m : ℕ) (u : Fin m → SX) (hF : 𝒮.IsRegularZeroEnumeration N DN O t l m u) :
    (∀ i, (t, 𝒮.configScale.toCompletedLevel (7 + 1) (u i)) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ∧
      Function.Surjective ((𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) (u i)))) ∧
    (∀ i j γ, 𝒮.configScale.toCompletedLevel (7 + 1) (u j) = 𝒢.action t γ (𝒮.configScale.toCompletedLevel (7 + 1) (u i)) → i = j) ∧
    ∀ y, (t, y) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet → ∃ i γ, y = 𝒢.action t γ (𝒮.configScale.toCompletedLevel (7 + 1) (u i)) := by
  obtain ⟨hG, hL⟩ := isAdmissible_and_perturbedSystem_isAdmissible 𝒮 𝒢 val N DN O hV hR hJ hN hO l
  have hzeros := (Fact.out : PerturbedZeroSmoothModGauge) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ n N DN O hN hO l t
  have hVal := (Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hGa := (Fact.out : SliceCompletionSmoothGauge) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  refine ⟨fun i => ?_, fun i j γ h => ?_, fun y hy => ?_⟩
  · have hz := (hzeros.1 (u i)).2 ⟨ht, hIrr t (u i), hF.isPerturbedZero i⟩
    refine ⟨hz, ?_⟩
    have hinj := ((Fact.out : PerturbedDeformationKernelSmooth) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ n N DN O hN l t
      (u i)).1.2 (hF.isPerturbedRegular i)
    obtain ⟨hFr, hI⟩ := perturbedSystem_isFiniteIndex_and_index_eq_zero 𝒮 𝒢 val N DN O hV hR hJ hN l t (u i) (hind _)
    exact linearizedEquation_surjective_of_deformationOperator_surjective _ (bijective_of_isInvertible _ (isInvertible_of_injective_of_index_eq_zero _ hFr hI hinj)).2
  · obtain ⟨g, hg, -, hgu⟩ := hGa.1 t γ (u i) (u j) h.symm
    exact hF.eq_of_gaugeAct_eq i j g hg hgu
  · obtain ⟨γ, u', hγ, hz'⟩ := hzeros.2 y hy
    have hZ := ((hzeros.1 u').1 hz').2.2
    obtain ⟨i, g, hg, hgu⟩ := hF.exists_gaugeAct_eq u' hZ
    obtain ⟨γ', hγ'⟩ := hVal.1 g hg
    have h1 := (hVal.2.1 g γ' hγ').2.1 t (u i)
    rw [hgu] at h1
    refine ⟨i, γ⁻¹ * γ', ?_⟩
    rw [hG.act_mul, h1, ← hγ, ← hG.act_mul, inv_mul_cancel, hG.act_one]

theorem exists_isRegularZeroEnumeration_of_isRegularAt [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact PerturbationExtendsToCompletion]
    [Fact PerturbedZeroSmoothModGauge] [Fact PerturbedDeformationKernelSmooth] [Fact OperationsPreserveAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] [Fact IndexCalculus]
    [Fact IndexStability] [Fact ApproximableIsClosedIdeal]
    (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (hJ : IsOpen J) (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j))
    (hO : 𝒮.IsInvariantOpenDomain O) (hIrr : ∀ t u, 𝒮.IsIrreducible t u) (t : ℝ) (ht : t ∈ J) (hind : ∀ x, index (𝒢.deformationOperator t x) = 0)
    (l : RealCoordinateSpace n) (hReg : (𝒮.perturbedSystem N O 𝒢 l).IsRegularAt t) : ∃ m u, 𝒮.IsRegularZeroEnumeration N DN O t l m u := by
  obtain ⟨hG, hL⟩ := isAdmissible_and_perturbedSystem_isAdmissible 𝒮 𝒢 val N DN O hV hR hJ hN hO l
  have hzeros := (Fact.out : PerturbedZeroSmoothModGauge) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ n N DN O hN hO l t
  have hVal := (Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hGa := (Fact.out : SliceCompletionSmoothGauge) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  obtain ⟨hfin, hsurj⟩ := hReg
  have : Finite ((𝒮.perturbedSystem N O 𝒢 l).orbitZeroSetOn {t}) := hfin.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((𝒮.perturbedSystem N O 𝒢 l).orbitZeroSetOn {t})
  have key : ∀ i : Fin m, ∃ w : SX, (t, 𝒮.configScale.toCompletedLevel (7 + 1) w) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ∧
      (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) w) = (e.symm i).1 := by
    intro i
    obtain ⟨⟨t', x⟩, ⟨hz, ht'⟩, hπ⟩ := (e.symm i).2
    have ht'' : t' = t := ht'
    subst ht''
    obtain ⟨γ, w, hγ, hw⟩ := hzeros.2 x hz
    exact ⟨w, hw, (toOrbitSpace_eq_of_eq_action (𝒮.perturbedSystem N O 𝒢 l) γ hγ.symm).symm.trans hπ⟩
  choose u hu hπu using key
  refine ⟨m, u, ⟨fun i => ((hzeros.1 (u i)).1 (hu i)).2.2, fun i => ?_, fun i j g hg h => ?_,
    fun u' hu' => ?_⟩⟩
  · have hT := deformationOperator_surjective_of_linearizedEquation_surjective (𝒮.perturbedSystem N O 𝒢 l) hL (hu i) (hsurj _ (hu i))
    obtain ⟨hFr, hI⟩ := perturbedSystem_isFiniteIndex_and_index_eq_zero 𝒮 𝒢 val N DN O hV hR hJ hN l t (u i) (hind _)
    exact ((Fact.out : PerturbedDeformationKernelSmooth) SX SY SL SV SA ST 𝒮 hV J G 𝒢 val hR hJ n N DN O hN l t
      (u i)).1.1 (bijective_of_isInvertible _ (isInvertible_of_surjective_of_index_eq_zero _ hFr hI hT)).1
  · obtain ⟨γ, hγ⟩ := hVal.1 g hg
    have h1 := (hVal.2.1 g γ hγ).2.1 t (u i)
    rw [h] at h1
    have h2 : (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) (u i)) =
        (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) (u j)) := toOrbitSpace_eq_of_eq_action (𝒮.perturbedSystem N O 𝒢 l) γ h1.symm
    rw [hπu, hπu] at h2
    exact e.symm.injective (Subtype.ext h2)
  · have hz := (hzeros.1 u').2 ⟨ht, hIrr t u', hu'⟩
    have hq : (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) u') ∈ (𝒮.perturbedSystem N O 𝒢 l).orbitZeroSetOn {t} :=
      ⟨(t, 𝒮.configScale.toCompletedLevel (7 + 1) u'), ⟨hz, mem_singleton t⟩, rfl⟩
    have h2 : (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) (u (e ⟨_, hq⟩))) =
        (𝒮.perturbedSystem N O 𝒢 l).toOrbitSpace (t, 𝒮.configScale.toCompletedLevel (7 + 1) u') := by
      rw [hπu, Equiv.symm_apply_apply]
    obtain ⟨-, γ, hγ⟩ := (((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (𝒮.perturbedSystem N O 𝒢 l) hL).2.2.1 _ _).1 h2
    obtain ⟨g, hg, -, hgu⟩ := hGa.1 t γ (u (e ⟨_, hq⟩)) u' hγ.symm
    exact ⟨e ⟨_, hq⟩, g, hg, hgu⟩

end
end PerturbedSystemRegularity
open PerturbedSystemRegularity

theorem smoothRegularity_iff_completionRegularity [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact PerturbationExtendsToCompletion]
    [Fact PerturbedZeroSmoothModGauge] [Fact PerturbedDeformationKernelSmooth] [Fact OperationsPreserveAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] [Fact IndexCalculus]
    [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : RegularZerosCorrespond := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ n N DN O hN hO hIrr t ht hind l
  exact ⟨exists_isRegularZeroEnumeration_of_isRegularAt 𝒮 𝒢 val N DN O hV hR hJ hN hO hIrr t ht hind l,
    fun m u hF => perturbedSystem_regular_of_enumeration 𝒮 𝒢 val N DN O hV hR hJ hN hO hIrr t ht hind l m u hF⟩

instance instFactRegularZerosCorrespond
    [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact PerturbationExtendsToCompletion]
    [Fact PerturbedZeroSmoothModGauge] [Fact PerturbedDeformationKernelSmooth] [Fact OperationsPreserveAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] [Fact IndexCalculus]
    [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : Fact RegularZerosCorrespond := ⟨smoothRegularity_iff_completionRegularity⟩

end MonopoleEquations
