import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationSolutions
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationAdmissibleDomains
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChargeConjugationSymmetry

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def constPath (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (A₀ : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A₀) : DeformationPath B where
  metric := fun _ => M
  coupling := fun _ => c
  perturbation := fun _ => 0
  referencePotential := fun _ => A₀
  isSmoothFamily_metric a := (M.frame_isSmoothOn a).contDiffOn.comp contDiffOn_snd fun z hz => hz.2
  contDiff_coupling := contDiff_const
  contDiffOn_perturbation a := contDiffOn_const
  isSmoothSection_perturbation t := ⟨fun a => contDiffOn_const, fun a b x hx => by simp⟩
  adjointAction_perturbation_eq t a x g hg := by simp
  contDiffOn_referencePotential a := (hA.smooth a).comp contDiffOn_snd fun z hz => hz.2
  isConnection_referencePotential _ := hA
end
end ChargeConjugationSymmetry

open ChargeConjugationSymmetry in
theorem equationDegreeChargeConjDoubling_of_properties [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact ExistsOppositeOrientationRealization] [Fact RealizationDegreeChargeConjInvariant] [Fact GaugeDegreeProperties]
    [Fact GeometricSystemCorrespondence] [Fact GeometricSystemExists] [Fact ConjFactorIsAutomorphism] [Fact ExistsConnection] : EquationDegreeChargeConjDoubling := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B hX hV hOri M c N hind hN b cc hc htr hCP hNc
  have hC : ConjFactorIsAutomorphism := Fact.out
  refine ⟨fun z hz => isPerturbedSolution_chargeConj hC hc htr hNc hz, fun O O₁ hO hO₁ =>
    ⟨isAdmissibleDomain_preimage_chargeConj hC hc htr hO₁, fun hsub1 hsub2 hdisj hcov n hdeg => ?_⟩⟩
  obtain ⟨A₀, hA₀⟩ := (Fact.out (p := ExistsConnection)) M hP
  let 𝒟 : DeformationPath B := constPath M c A₀ hA₀
  have hM : ∀ t, 𝒟.metric t = M := fun _ => rfl
  have hAc : ∀ t, 𝒟.referencePotential t = 𝒟.referencePotential 0 := fun _ => rfl
  have hcfg : ∀ t (u : B.configCocycle.smoothSections), M.IsSmoothConfiguration (𝒟.configuration t u.1) := fun t u => by
    obtain ⟨𝒮, h𝒮⟩ := (Fact.out : GeometricSystemExists) X 𝒜 r s V P hP B 𝒟
    exact ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 t).1 u
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ℛ₀⟩ := (Fact.out : OrientedRealizationExists) X 𝒜 r s V P hP B 𝒟 (Ioo (-1) 1) (-1) 1 0 hOri isOpen_Ioo
    Ioo_subset_Icc_self hind
  have hD : 𝒟.IsAdmissibleDomain (pathPreimage 𝒟 O) := isAdmissibleDomain_pathPreimage 𝒟 hM hAc hcfg hO
  have hD₁ : 𝒟.IsAdmissibleDomain (pathPreimage 𝒟 O₁) := isAdmissibleDomain_pathPreimage 𝒟 hM hAc hcfg hO₁
  have hO₂ : M.IsAdmissibleDomain {z | z.chargeConj b cc ∈ O₁} := isAdmissibleDomain_preimage_chargeConj hC hc htr hO₁
  have hD₂ : 𝒟.IsAdmissibleDomain (pathPreimage 𝒟 {z | z.chargeConj b cc ∈ O₁}) := isAdmissibleDomain_pathPreimage 𝒟 hM hAc hcfg hO₂
  obtain ⟨𝒟₁, J₁, ℛ₁, N₁, Ô₀, t₁, ht₁, hN₁, hD₀, he₁, hc₁, hη₁, hNN₁, hmem₁, hdeg₁⟩ := hdeg
  have hiso := (Fact.out : RealizationDegreeUniqueUpToSign) X 𝒜 r s V P hP B 𝒟₁ 𝒟 J₁ (Ioo (-1) 1) ℛ₁ ℛ₀ N₁ (fun _ => N) Ô₀
    (pathPreimage 𝒟 O₁) t₁ 0 ht₁ h0 hN₁ hN hD₀ hD₁ he₁ hc₁ hη₁ hNN₁ (fun u u' eA eΦ => by
      rw [hmem₁ u]
      constructor
      · rintro ⟨c', hc', h1, h2⟩
        exact ⟨c', hc', fun a x hx => (h1 a hx).trans (eA a hx), fun a x hx => (h2 a hx).trans (eΦ a hx)⟩
      · rintro ⟨c', hc', h1, h2⟩
        exact ⟨c', hc', fun a x hx => (h1 a hx).trans (eA a hx).symm,
          fun a x hx => (h2 a hx).trans (eΦ a hx).symm⟩) n hdeg₁
  have hreal : ∃ ℛ : OrientedCompletedRealization 𝒟 (Ioo (-1) 1), ℛ.HasPerturbedDegree (fun _ => N) (pathPreimage 𝒟 O₁) 0 n := by
    rcases hiso with h | h
    · exact ⟨ℛ₀, h⟩
    · obtain ⟨ℛ', hℛ'⟩ := (Fact.out : ExistsOppositeOrientationRealization) X 𝒜 r s V P hP B hX hV 𝒟 (Ioo (-1) 1) ℛ₀
      have := hℛ' (fun _ => N) (pathPreimage 𝒟 O₁) 0 (-n) h0 hN hD₁ h
      rw [neg_neg] at this
      exact ⟨ℛ', this⟩
  obtain ⟨ℛ, hℛ⟩ := hreal
  have hEq : ∀ u u' : B.configCocycle.smoothSections, 𝒜.EqOnTargets ((𝒟.configuration 0 u.1).chargeConj b cc).potential (𝒟.configuration 0 u'.1).potential →
      𝒜.EqOnTargets ((𝒟.configuration 0 u.1).chargeConj b cc).matterField (𝒟.configuration 0 u'.1).matterField →
      𝒜.EqOnTargets ((𝒟.configuration 0 u'.1).chargeConj b cc).potential (𝒟.configuration 0 u.1).potential ∧
      𝒜.EqOnTargets ((𝒟.configuration 0 u'.1).chargeConj b cc).matterField (𝒟.configuration 0 u.1).matterField := fun u u' eA eΦ => by
    have := chargeConj_eqOnTargets (b := b) (cc := cc) eA eΦ
    rw [chargeConj_chargeConj hc] at this
    exact ⟨fun a x hx => (this.1 a hx).symm, fun a x hx => (this.2 a hx).symm⟩
  have hconj := (Fact.out : RealizationDegreeChargeConjInvariant) X 𝒜 r s V P hP B 𝒟 (Ioo (-1) 1) ℛ (fun _ => N) (pathPreimage 𝒟 O₁)
    (pathPreimage 𝒟 {z | z.chargeConj b cc ∈ O₁}) 0 b cc h0 hN hD₁ hD₂ hc htr hCP (fun a x _ => rfl)
    (fun a x hx v => hNc a x hx v) (fun u u' eA eΦ => by
      obtain ⟨e1, e2⟩ := hEq u u' eA eΦ
      constructor
      · intro h
        have h1 := configuration_mem_of_mem_pathPreimage 𝒟 hO₁ hcfg h
        exact mem_pathPreimage_of_configuration_mem 𝒟 (show (𝒟.configuration 0 u'.1).chargeConj b cc ∈ O₁ from
          mem_of_eqOn_of_isAdmissibleDomain hO₁ h1 e1 e2 (isSmoothConfiguration_chargeConj hC hc htr (hcfg 0 u')))
      · intro h
        have h0' := configuration_mem_of_mem_pathPreimage 𝒟 hO₂ hcfg h
        have h1 : (𝒟.configuration 0 u'.1).chargeConj b cc ∈ O₁ := h0'
        exact mem_pathPreimage_of_configuration_mem 𝒟 (mem_of_eqOn_of_isAdmissibleDomain hO₁ h1 (fun a x hx => (e1 a hx).symm)
          (fun a x hx => (e2 a hx).symm) (hcfg 0 u))) n hℛ
  have hadd := ((Fact.out : GaugeDegreeProperties) X 𝒜 r s V P hP B 𝒟 (Ioo (-1) 1) ℛ (fun _ => N) hN (pathPreimage 𝒟 O) hD 0
    h0).2.2.2.2.2 (pathPreimage 𝒟 O₁) (pathPreimage 𝒟 {z | z.chargeConj b cc ∈ O₁}) n n hD₁ hD₂ (pathPreimage_mono 𝒟 hsub1)
    (pathPreimage_mono 𝒟 hsub2)
  have hdj : Disjoint (pathPreimage 𝒟 O₁) (pathPreimage 𝒟 {z | z.chargeConj b cc ∈ O₁}) :=
    Set.disjoint_left.2 fun p h1 h2 =>
      hdisj _ (configuration_mem_of_mem_pathPreimage 𝒟 hO₁ hcfg h1) (hcfg _ _) (configuration_mem_of_mem_pathPreimage 𝒟 hO₂ hcfg h2)
  have h2n := hadd.2 hdj (fun u hu => by
    have m := configuration_mem_of_mem_pathPreimage 𝒟 hO hcfg hu.1
    have hsol : M.IsPerturbedSolution c 0 N (𝒟.configuration 0 u.1) := hu.2
    rcases hcov _ m hsol with h | h
    · exact Or.inl (mem_pathPreimage_of_configuration_mem 𝒟 h)
    · exact Or.inr (mem_pathPreimage_of_configuration_mem 𝒟 (show 𝒟.configuration 0 u.1 ∈ {z | z.chargeConj b cc ∈ O₁} from h))) hℛ hconj
  refine ⟨𝒟, Ioo (-1) 1, ℛ, fun _ => N, pathPreimage 𝒟 O, 0, h0, hN, hD, fun a x _ => rfl, rfl,
    fun a x _ => rfl, fun a x _ => rfl, fun u => Iff.rfl, ?_⟩
  rw [two_mul]
  exact h2n

instance instFactGaugeConjugation
    [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact ExistsOppositeOrientationRealization] [Fact RealizationDegreeChargeConjInvariant] [Fact GaugeDegreeProperties] [Fact GeometricSystemCorrespondence]
    [Fact GeometricSystemExists] [Fact ConjFactorIsAutomorphism] [Fact ExistsConnection] : Fact EquationDegreeChargeConjDoubling := ⟨equationDegreeChargeConjDoubling_of_properties⟩
end MonopoleEquations
