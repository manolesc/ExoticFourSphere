import MonopoleEquations.WeightedAnalysis.ExponentialCompletedLevelInclusion
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeGroupExponential

variable {D : CouplingPath} {𝒮 : D.GaugeSliceSystem}

theorem expCompletedLevel_ofInfinitesimalGauge_mem_image_gaugeGroup (hM : D.IsConcreteRealization 𝒮) (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hgood : 𝒮.algebraScale.IsAdmissible)
    (hA : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul) (m : ℕ) (hm : 7 ≤ m)
    (E : ℂ → 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra) (c : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ)
    (hev : ∀ g, c (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g ∧ ∀ z ∈ originComplement, E z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z)
    (hmul : ∀ x y, c (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = c x * c y ∧
      ∀ z ∈ originComplement, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = (E z x).mul (E z y))
    (hone : ∀ z ∈ originComplement, fibreAlgebraFunction 𝒮.one z = fibreOne) (hj : ∀ z ∈ originComplement, ∀ ξ, fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ) z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z))
    (L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) (hL : ∀ w w', L w w' = w.mul w')
    (hexp : ∀ ξ, NormedSpace.exp (L (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ)) (FibreAlgebra.mk 1 1 1 1) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
    (hmkg : ∀ g a p q, (FibreAlgebra.mk g a p q : ModelFibreAlgebra).gaugePart = g) (ξ : D.GaugeAlgebraSectionSpace) :
    𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup := by
  have hex := (hI _ 𝒮.algebraScale).2.2.1 hgood.hasInjectiveInclusion hgood.isCompleteAllLevels m (𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)))
    (fun k hk => ⟨_, inclusion_expCompletedLevel_toCompletedLevel hE hA k m hm hk (𝒮.ofInfinitesimalGauge ξ)⟩)
  obtain ⟨s, hs⟩ := hex
  have hc0 : ∀ y, c (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) y) = (0 : ℝ →L[ℝ] ℝ) (c y) :=
    fun y => (hmul _ y).1.trans ((congrArg (· * c y) ((hev _).1.trans (hM.ofInfinitesimalGauge_eq ξ).1)).trans (by simp))
  have hcs : scalarPart s = 1 :=
    calc scalarPart s = c (𝒮.algebraScale.toCompletedLevel m s) := (hev s).1.symm
      _ = c (𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ))) := congrArg c hs
      _ = NormedSpace.exp (0 : ℝ →L[ℝ] ℝ) (c (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) := apply_exp_apply_eq_exp_apply c _ 0 hc0 _
      _ = c (𝒮.algebraScale.toCompletedLevel m 𝒮.one) := (congrArg (fun T : ℝ →L[ℝ] ℝ => T (c (𝒮.algebraScale.toCompletedLevel m 𝒮.one)))
          (NormedSpace.exp_zero : NormedSpace.exp (0 : ℝ →L[ℝ] ℝ) = 1)).trans (ContinuousLinearMap.one_apply _)
      _ = 1 := (hev _).1.trans hM.one_eq.1
  refine ⟨s, (hM.mem_gaugeGroup_iff s).2 ⟨hcs, fun z hz => ?_⟩, hs⟩
  have hEz : ∀ y, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) y) =
      L (E z (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ))) (E z y) := fun y => ((hmul _ y).2 z hz).trans (hL _ _).symm
  have hx : fibreAlgebraFunction s z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeAlgebraFunction ξ z))) := by
    have e1 : E z (𝒮.algebraScale.toCompletedLevel m s) = NormedSpace.exp (L (E z (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)))) (E z (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) :=
      (congrArg (E z) hs).trans (apply_exp_apply_eq_exp_apply (E z) _ _ hEz _)
    calc fibreAlgebraFunction s z = E z (𝒮.algebraScale.toCompletedLevel m s) := ((hev s).2 z hz).symm
      _ = NormedSpace.exp (L (E z (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)))) (E z (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) := e1
      _ = NormedSpace.exp (L (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z))) (E z (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) :=
          congrArg (fun w => NormedSpace.exp (L w) (E z (𝒮.algebraScale.toCompletedLevel m 𝒮.one))) (((hev _).2 z hz).trans (hj z hz ξ))
      _ = NormedSpace.exp (L (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z))) (FibreAlgebra.mk 1 1 1 1) :=
          congrArg (fun w => NormedSpace.exp (L (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z))) w) (((hev _).2 z hz).trans (hone z hz))
      _ = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeAlgebraFunction ξ z))) := hexp _
  have hG : gaugeTransformation s z = NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeAlgebraFunction ξ z)) := by
    unfold gaugeTransformation; rw [hx]; exact hmkg _ _ _ _
  rw [hG, hx]
  exact ⟨exp_toGaugeAlgebra_mem_unitary _, rfl⟩

theorem exists_mem_range_of_expCompletedLevel_mem_gaugeGroup (hM : D.IsConcreteRealization 𝒮) (m : ℕ) (E : ℂ → 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra) (c : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ) (C : ℝ)
    (hev : ∀ g, c (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g ∧ ∀ z ∈ originComplement, E z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z)
    (hC : ∀ z ∈ originComplement, ‖E z‖ ≤ C) (hinj : ∀ x, (∀ z ∈ originComplement, E z x = 0) → x = 0)
    (hmul : ∀ x y, ∀ z ∈ originComplement, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = (E z x).mul (E z y))
    (hjj : ∀ x, ∀ z ∈ originComplement, E z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) =
      bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (E z x).gaugePart))
    (hone : ∀ z ∈ originComplement, fibreAlgebraFunction 𝒮.one z = fibreOne)
    (L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) (hL : ∀ w w', L w w' = w.mul w') (ε0 : ℝ) (hε0 : 0 < ε0)
    (hlog : ∀ η : ModelFibreAlgebra, ‖η‖ < ε0 → ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2),
      NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g → η = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart)) :
    ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expCompletedLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
      η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge) := by
  have hD : 0 < max C 0 + 1 := by positivity
  refine ⟨ε0 / (max C 0 + 1), by positivity, fun η hη hmem => ?_⟩
  obtain ⟨h, hh, he⟩ := hmem
  have hG := (hM.mem_gaugeGroup_iff h).1 hh
  refine ⟨𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge η, sub_eq_zero.1 (hinj _ fun z hz => ?_)⟩
  have hnorm : ‖E z η‖ < ε0 := by
    have h1 : ‖E z‖ ≤ max C 0 + 1 :=
      (hC z hz).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    calc ‖E z η‖ ≤ ‖E z‖ * ‖η‖ := (E z).le_opNorm η
      _ ≤ (max C 0 + 1) * ‖η‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < (max C 0 + 1) * (ε0 / (max C 0 + 1)) := mul_lt_mul_of_pos_left hη hD
      _ = ε0 := by field_simp
  have hEz : ∀ y, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul η y) = L (E z η) (E z y) :=
    fun y => (hmul η y z hz).trans (hL _ _).symm
  have he2 : NormedSpace.exp (L (E z η)) (FibreAlgebra.mk 1 1 1 1) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation h z) :=
    calc NormedSpace.exp (L (E z η)) (FibreAlgebra.mk 1 1 1 1) = NormedSpace.exp (L (E z η)) (E z (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) :=
          congrArg (fun w => NormedSpace.exp (L (E z η)) w) (((hev 𝒮.one).2 z hz).trans (hone z hz)).symm
      _ = E z (𝒮.expCompletedLevel m η) := (apply_exp_apply_eq_exp_apply (E z) _ _ hEz _).symm
      _ = E z (𝒮.algebraScale.toCompletedLevel m h) := congrArg (E z) he.symm
      _ = fibreAlgebraFunction h z := (hev h).2 z hz
      _ = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation h z) := (hG.2 z hz).2
  have hl := hlog (E z η) hnorm (gaugeTransformation h z) (hG.2 z hz).1 he2
  exact (map_sub (E z) _ _).trans (sub_eq_zero.2 ((hjj η z hz).trans hl.symm))

end PlanarGaugeGroupExponential
end MonopoleEquations
