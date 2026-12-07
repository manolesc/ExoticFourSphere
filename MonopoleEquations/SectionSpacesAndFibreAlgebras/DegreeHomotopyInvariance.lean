import MonopoleEquations.SectionSpacesAndFibreAlgebras.HomotopySectionPreimage
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open DegreeHomotopyInvariance

theorem equationDegreeHomotopyInvariant [Fact ExistsDeformationPathOfSmooth] [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact GaugeDegreeProperties] [Fact GeometricSystemCorrespondence]
    [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] : EquationDegreeHomotopyInvariant := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B hOri M c N O hM hc hind hN hDom hCpt n hdeg
  obtain ⟨𝒟, hM', hc', hη⟩ := (Fact.out : ExistsDeformationPathOfSmooth) X 𝒜 r s V P hP B M c hM hc
  subst hM' hc'
  obtain ⟨ℛ⟩ := (Fact.out : OrientedRealizationExists) X 𝒜 r s V P hP B 𝒟 (Ioo (-1) 2) (-1) 2 0 hOri isOpen_Ioo
    Ioo_subset_Icc_self hind
  have hηt : ∀ t, 𝒜.EqOnTargets (𝒟.perturbation t) 0 := fun t a x _ => by rw [hη]; rfl
  have hD := isAdmissibleDomain_sectionPreimage 𝒟 (isSmoothConfiguration_configuration hP ℛ) hDom
  have hCp := isCompactModuloGauge_sectionPreimage hP 𝒟 hη (isSmoothConfiguration_configuration hP ℛ) (exists_section_configuration_eqOnTargets hP ℛ) hDom hCpt
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hG := (Fact.out : GaugeDegreeProperties) X 𝒜 r s V P hP B 𝒟 (Ioo (-1) 2) ℛ N hN (sectionPreimage 𝒟 O) hD 0 h0
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hsub : uIcc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := by
    rw [hI]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases hasPerturbedDegree_or_neg_of_hasEquationDegree hP ℛ h0 hN hDom hD (hηt 0) hdeg with h | h
  · exact ⟨n, Or.inl rfl, hasEquationDegree_of_hasPerturbedDegree hP ℛ h1 hN hDom hD (hηt 1)
      (hG.2.2.2.1 1 n hsub (by rw [hI]; exact hCp) h)⟩
  · exact ⟨-n, Or.inr rfl, hasEquationDegree_of_hasPerturbedDegree hP ℛ h1 hN hDom hD (hηt 1)
      (hG.2.2.2.1 1 (-n) hsub (by rw [hI]; exact hCp) h)⟩

instance instFactGaugeDegreeHomotopyInvariance
    [Fact ExistsDeformationPathOfSmooth] [Fact OrientedRealizationExists] [Fact RealizationDegreeUniqueUpToSign] [Fact GaugeDegreeProperties] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations]
    [Fact HasGaugeActionLaws] : Fact EquationDegreeHomotopyInvariant := ⟨equationDegreeHomotopyInvariant⟩

end MonopoleEquations
