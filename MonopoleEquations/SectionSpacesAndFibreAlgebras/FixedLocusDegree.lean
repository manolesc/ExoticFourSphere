import MonopoleEquations.SectionSpacesAndFibreAlgebras.EquationDegreeOfPerturbedDegree

open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open ConstantPathDegree

theorem fixedLocusDegree_of_realizationProperties [Fact ExistsConnection] [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact ExistsOppositeOrientationRealization] [Fact GaugeDegreeProperties] [Fact RealizationSignProperties]
    [Fact GeometricSystemCorrespondence] [Fact HasGaugeActionLaws] [Fact HasSmoothOperations] : EquationDegreeBasicProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B hX hV hOri M c N hind hN O hD
  obtain ⟨A₀, hA⟩ := (@Fact.out ExistsConnection _) M hP
  obtain ⟨ℛ⟩ := (Fact.out : OrientedRealizationExists) X 𝒜 r s V P hP B (constPath M c A₀ hA) (Ioo (-1) 1) (-1) 1 0 hOri isOpen_Ioo
    Ioo_subset_Icc_self hind
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hGD : ∀ O', M.IsAdmissibleDomain O' → _ := fun O' hD' => (Fact.out : GaugeDegreeProperties) X 𝒜 r s V P hP B (constPath M c A₀ hA)
    (Ioo (-1) 1) ℛ (fun _ => N) hN (sectionDomain (constPath M c A₀ hA) O') (isAdmissibleDomain_sectionDomain hP ℛ hD') 0 h0
  have hK : ∀ O', M.IsAdmissibleDomain O' → ∀ n, _ := fun O' hD' n => hasEquationDegree_iff_hasPerturbedDegree hP hX hV ℛ h0 hN hD' n
  have hGA := (@Fact.out HasGaugeActionLaws _) M c hP
  have hGeo := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B _ ℛ.scaledSystem ℛ.isGeometric 0).2.1
  refine ⟨fun hC => ?_, fun hz => ?_, fun n h => hasEquationDegree_neg hP hX hV h, fun n z hz hinj hsurj => ?_,
    fun O₁ O₂ n₁ n₂ hD₁ hD₂ h₁ h₂ => ?_⟩
  · obtain ⟨n, hn⟩ := (hGD O hD).2.1 (isCompactModuloGauge_sectionDomain hP ℛ hD N hC)
    exact ⟨n, (hK O hD n).2 (Or.inl hn)⟩
  · refine (hK O hD 0).2 (Or.inl ((hGD O hD).2.2.1 (fun u hu => ?_)))
    have h := (isSolutionInDomain_constPath_iff hP ℛ hD N 0 u).1 hu
    exact hz _ h.1 h.2
  · choose u hA' hΦ' using fun i => hGeo (z i) (hz i).2.1.1
    have sA : ∀ i, 𝒜.EqOnTargets (z i).potential ((constPath M c A₀ hA).configuration 0 (u i).1).potential := fun i a x hx => (hA' i a hx).symm
    have sΦ : ∀ i, 𝒜.EqOnTargets (z i).matterField ((constPath M c A₀ hA).configuration 0 (u i).1).matterField := fun i a x hx => (hΦ' i a hx).symm
    have geq : ∀ i, M.IsGaugeEquivalent (z i) ((constPath M c A₀ hA).configuration 0 (u i).1) := fun i =>
      ⟨fun _ _ => 1, hGA.isGaugeTransformation_one, by rw [hGA.gaugeTransform_one]; exact hA' i, by rw [hGA.gaugeTransform_one]; exact hΦ' i⟩
    have hZ : ∀ i, (constPath M c A₀ hA).IsSolutionInDomain (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) (0, u i) := fun i =>
      (isSolutionInDomain_constPath_iff hP ℛ hD N 0 (u i)).2 ⟨(mem_sectionDomain_iff hP ℛ hD 0 (u i)).1 ⟨z i, (hz i).1, sA i, sΦ i⟩,
        isPerturbedSolution_congr M c 0 N (hz i).2.1 (isSmoothConfiguration_constPath_configuration hP ℛ (u i)) (sA i) (sΦ i)⟩
    have hIrr : ∀ i, M.HasTrivialStabilizer ((constPath M c A₀ hA).configuration 0 (u i).1) := fun i => isIrreducible_congr M (hz i).2.2.1 (sA i) (sΦ i)
    have hReg : ∀ i, M.IsRegular c N ((constPath M c A₀ hA).configuration 0 (u i).1) := fun i =>
      (isRegular_congr M c N (sA i) (sΦ i)).1 (hz i).2.2.2
    have hdegS := (hGD O hD).2.2.2.2.1 (n + 1) u (fun i => ⟨hZ i, hIrr i, hReg i⟩)
      (fun i j h => hinj i j (hGA.isGaugeEquivalent_equivalence.trans (geq i) (hGA.isGaugeEquivalent_equivalence.trans h (hGA.isGaugeEquivalent_equivalence.symm (geq j)))))
      (fun v hv => by
        obtain ⟨h1, h2⟩ := (isSolutionInDomain_constPath_iff hP ℛ hD N 0 v).1 hv
        obtain ⟨i, hi⟩ := hsurj _ h1 h2
        exact ⟨i, hGA.isGaugeEquivalent_equivalence.trans (hGA.isGaugeEquivalent_equivalence.symm (geq i)) hi⟩)
    have hS := (Fact.out : RealizationSignProperties) X 𝒜 r s V P hP B (constPath M c A₀ hA) (Ioo (-1) 1) ℛ (fun _ => N) hN 0 h0
    have hrs : ∀ i, M.configurationRelativeSign c N (z 0) (z i) = ℛ.configurationSign (fun _ => N) 0 (u 0) * ℛ.configurationSign (fun _ => N) 0 (u i) := fun i => by
      rw [configurationRelativeSign_congr M c N (sA 0) (sΦ 0) (sA i) (sΦ i)]
      exact ((hS (u 0)).2.2 (u i) (hIrr 0) (hReg 0) (hReg i)).symm
    have hsum : ∑ i, M.configurationRelativeSign c N (z 0) (z i) =
        ℛ.configurationSign (fun _ => N) 0 (u 0) * ∑ i, ℛ.configurationSign (fun _ => N) 0 (u i) := by
      simp only [hrs, ← Finset.mul_sum]
    rcases (hS (u 0)).2.1 with h1 | h1
    · rw [hsum, h1, one_mul]; exact (hK O hD _).2 (Or.inl hdegS)
    · rw [hsum, h1, neg_one_mul]; exact (hK O hD _).2 (Or.inr (by rw [neg_neg]; exact hdegS))
  · have sub : ∀ O', O' ⊆ O → sectionDomain (constPath M c A₀ hA) O' ⊆ sectionDomain (constPath M c A₀ hA) O := fun O' h' z hz' => by
      obtain ⟨c', hc', k⟩ := hz'
      exact ⟨c', h' hc', k⟩
    have back : ∀ O' u, (constPath M c A₀ hA).configuration 0 u.1 ∈ O' → ((0 : ℝ), u) ∈ sectionDomain (constPath M c A₀ hA) O' :=
      fun O' u h => ⟨_, h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨fun hcov => ?_, fun hdisj hcov hd1 hd2 => ?_⟩
    · have hex : ∀ m, ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) 0 m ↔
          ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O₁) 0 m := fun m =>
        ((hGD O hD).2.2.2.2.2 _ _ m m (isAdmissibleDomain_sectionDomain hP ℛ hD₁) (isAdmissibleDomain_sectionDomain hP ℛ hD₁) (sub O₁ h₁) (sub O₁ h₁)).1
          (fun u hu => by
            have h := (isSolutionInDomain_constPath_iff hP ℛ hD N 0 u).1 hu
            exact back O₁ u (hcov _ h.1 h.2))
      rw [hK O hD n₁, hK O₁ hD₁ n₁, hex, hex]
    · have hdj : Disjoint (sectionDomain (constPath M c A₀ hA) O₁) (sectionDomain (constPath M c A₀ hA) O₂) :=
        Set.disjoint_left.2 fun zz hz1 hz2 => by
          obtain ⟨t, u⟩ := zz
          rw [mem_sectionDomain_iff hP ℛ hD₁] at hz1
          rw [mem_sectionDomain_iff hP ℛ hD₂] at hz2
          exact hdisj _ hz1 (isSmoothConfiguration_constPath_configuration hP ℛ u) hz2
      have add : ∀ m₁ m₂, ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O₁) 0 m₁ →
          ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O₂) 0 m₂ →
          ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) 0 (m₁ + m₂) := fun m₁ m₂ e1 e2 =>
        ((hGD O hD).2.2.2.2.2 _ _ m₁ m₂ (isAdmissibleDomain_sectionDomain hP ℛ hD₁) (isAdmissibleDomain_sectionDomain hP ℛ hD₂) (sub O₁ h₁) (sub O₂ h₂)).2 hdj
          (fun u hu => by
            have h := (isSolutionInDomain_constPath_iff hP ℛ hD N 0 u).1 hu
            rcases hcov _ h.1 h.2 with h' | h'
            · exact Or.inl (back O₁ u h')
            · exact Or.inr (back O₂ u h')) e1 e2
      rcases (hK O₁ hD₁ n₁).1 hd1 with e1 | e1 <;> rcases (hK O₂ hD₂ n₂).1 hd2 with e2 | e2
      · exact Or.inl ((hK O hD _).2 (Or.inl (add _ _ e1 e2)))
      · refine Or.inr ((hK O hD _).2 (Or.inl ?_))
        have := add _ _ e1 e2; rwa [← sub_eq_add_neg] at this
      · refine Or.inr ((hK O hD _).2 (Or.inr ?_))
        have := add _ _ e1 e2; rwa [show -n₁ + n₂ = -(n₁ - n₂) by ring] at this
      · refine Or.inl ((hK O hD _).2 (Or.inr ?_))
        have := add _ _ e1 e2; rwa [show -n₁ + -n₂ = -(n₁ + n₂) by ring] at this

instance instFactEquationDegreeBasicProperties
    [Fact ExistsConnection] [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact ExistsOppositeOrientationRealization] [Fact GaugeDegreeProperties] [Fact RealizationSignProperties]
    [Fact GeometricSystemCorrespondence] [Fact HasGaugeActionLaws] [Fact HasSmoothOperations] : Fact EquationDegreeBasicProperties := ⟨fixedLocusDegree_of_realizationProperties⟩

end MonopoleEquations
