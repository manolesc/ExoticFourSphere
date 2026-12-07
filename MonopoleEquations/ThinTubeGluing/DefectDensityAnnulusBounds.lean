import MonopoleEquations.ThinTubeGluing.LimitDefectDensityIntegrals
open scoped Quaternion RealInnerProductSpace ContDiff Topology ENNReal
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LimitDefectDensityBounds

def threeHalvesPowPreimageAnnulus (R' J : ℝ) : Set ℂ := {u : ℂ | R' ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ < J}

section
variable [Fact CoverCoordinateDeckProperties]

theorem measurableSet_threeHalvesPowPreimageAnnulus (R' J : ℝ) : MeasurableSet (threeHalvesPowPreimageAnnulus R' J) :=
  (measurableSet_le measurable_const continuous_norm_threeHalvesPow.measurable).inter
    (measurableSet_lt continuous_norm_threeHalvesPow.measurable measurable_const)

theorem integrable_of_setIntegral_annulus_le (f : ℂ → ℝ) (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u) (R' C : ℝ)
    (hann : ∀ J, R' ≤ J → ∫ u in threeHalvesPowPreimageAnnulus R' J, f u ≤ C) : Integrable f := by
  have hB0 : IntegrableOn f {u | ‖threeHalvesPow u‖ < R'} := integrableOn_of_norm_threeHalvesPow_le hf R' _ fun u hu => by
    simp only [mem_ofPred_eq] at hu ⊢; exact hu.le
  have hA : ∀ J, IntegrableOn f (threeHalvesPowPreimageAnnulus R' J) := fun J => integrableOn_of_norm_threeHalvesPow_le hf J _ fun u hu => hu.2.le
  set S : ℕ → Set ℂ := fun n => {u | ‖threeHalvesPow u‖ < n} with hSdef
  have hbd : ∀ n : ℕ, ∫⁻ u in S n, ENNReal.ofReal (f u) ≤
      ENNReal.ofReal (∫ u in {u | ‖threeHalvesPow u‖ < R'}, f u) + ENNReal.ofReal C := by
    intro n
    set J := max (n : ℝ) R'
    have hsub : S n ⊆ {u | ‖threeHalvesPow u‖ < R'} ∪ threeHalvesPowPreimageAnnulus R' J := by
      intro u hu
      by_cases h : ‖threeHalvesPow u‖ < R'
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, lt_of_lt_of_le hu (le_max_left _ _)⟩
    calc ∫⁻ u in S n, ENNReal.ofReal (f u)
        ≤ ∫⁻ u in {u | ‖threeHalvesPow u‖ < R'} ∪ threeHalvesPowPreimageAnnulus R' J, ENNReal.ofReal (f u) := lintegral_mono_set hsub
      _ ≤ (∫⁻ u in {u | ‖threeHalvesPow u‖ < R'}, ENNReal.ofReal (f u)) + ∫⁻ u in threeHalvesPowPreimageAnnulus R' J, ENNReal.ofReal (f u) :=
          lintegral_union_le _ _ _
      _ ≤ _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hB0 (ae_of_all _ hnn),
            ← ofReal_integral_eq_lintegral_ofReal (hA J) (ae_of_all _ hnn)]
          gcongr
          exact hann J (le_max_right _ _)
  have hU : (⋃ n, S n) = univ := by
    ext u; simp only [mem_iUnion, mem_univ, iff_true, hSdef, mem_ofPred_eq]
    exact exists_nat_gt _
  have hdir : Directed (· ⊆ ·) S := by
    intro a b
    refine ⟨max a b, fun u (hu : ‖threeHalvesPow u‖ < a) => show ‖threeHalvesPow u‖ < ((max a b : ℕ) : ℝ) from
      lt_of_lt_of_le hu (by exact_mod_cast le_max_left a b),
      fun u (hu : ‖threeHalvesPow u‖ < b) => show ‖threeHalvesPow u‖ < ((max a b : ℕ) : ℝ) from
      lt_of_lt_of_le hu (by exact_mod_cast le_max_right a b)⟩
  have htot : ∫⁻ u, ENNReal.ofReal (f u) ≤
      ENNReal.ofReal (∫ u in {u | ‖threeHalvesPow u‖ < R'}, f u) + ENNReal.ofReal C := by
    rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le hbd
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
  exact lt_of_le_of_lt htot (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

end

section
variable [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility]

theorem setIntegral_annulus_le_setIntegral_annularBox (L : DeckLattice) (ρ : ℝ) (N : RealFourSpace → MatterSpace → EquationSpace) (hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hm : L.mesh ≤ 1 / 10)
    (h' : GaugeAmbientAlgebra 2 2) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) (z : ℂ → FieldSpace) (hz : ContDiff ℝ ∞ z) (hEq : IsThreefoldEquivariant h' z)
    (R' J : ℝ) (hJ : J < ρ) :
    ∫ u in threeHalvesPowPreimageAnnulus R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) (complexEmbedding u) * branchedCoverMetric.volumeDensity u ≤
      ∫ x in annularBox 1 R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨u1, -, u3, -, -, -, u7, -⟩ := (Fact.out : PlaneLiftCompatibility) z hz
  have hEqX : IsDeckEquivariantField L ρ h' (pullback z) := (u3 h').mp hEq L ρ
  have hdi : IsDeckInvariant L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z)) :=
    (((Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hbg).2 h' hh' (pullback z) u1.contDiffOn hEqX).1
  have p := (Fact.out : NormalizedIntegralProperties) L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z)) (continuous_defectDensity _ u1).continuousOn
    (fun x _ => defectDensity_nonneg _ _ _) R' J hJ
  have hw := p.2.2.2.2.2.1 (fun u => frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) (complexEmbedding u)) fun x _ => by
    show frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) x = frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) (complexEmbedding (planeComplexCoord x)); rw [← c8, u7]
  have hb := (p.2.2.2.2.2.2.1 hdi hm 1 le_rfl (by norm_num)).1
  rw [hw] at hb
  exact hb

theorem setIntegral_annulus_defectDensity_le {ι : Type} (l : Ultrafilter ι) (F : TubeFieldFamily ι) (N₀ : RealFourSpace → MatterSpace → EquationSpace)
    (hF : F.IsAdmissible (l : Filter ι) N₀) {K δ₁ δ₂ R₁ R₃ : ℝ} (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)
    (hZ : ∀ᶠ n in (l : Filter ι), IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ (F.lattice n) (F.radius n) (F.nonlinearity n) (F.gaugeElement n) (F.field n) ∧
      IsSmoothUnitaryOn (G n) (tube (F.radius n))) (z : ℂ → FieldSpace) (hz : ContDiff ℝ ∞ z) (h' : GaugeAmbientAlgebra 2 2)
    (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) (hEq : IsThreefoldEquivariant h' z)
    (hS : TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z)) (R' J : ℝ) (hR : R₃ ≤ R') (hR2 : 2 ≤ R')
    (hRJ : R' ≤ J) :
    ∫ u in threeHalvesPowPreimageAnnulus R' J, planarDefectDensity 1 3 branchedCoverMetric z u * branchedCoverMetric.volumeDensity u ≤ 200 * K := by
  obtain ⟨u1, -, -, -, u5, u6, -⟩ := (Fact.out : PlaneLiftCompatibility) z hz
  have hmesh : ∀ᶠ n in (l : Filter ι), (F.lattice n).mesh ≤ 1 / 10 :=
    (hF.eventually_isCloseToModel 0 (1 / 10) 0 (by norm_num)).mono fun n h => h.mesh_le
  have hrho : ∀ᶠ n in (l : Filter ι), J < F.radius n := hF.tendsto_radius.eventually (eventually_gt_atTop J)
  obtain ⟨n, hn1, hn2, hn3⟩ := (hF.eventually_isTubeBackground_and_solvesOn.and (hmesh.and hrho)).exists
  have hab := setIntegral_annulus_le_setIntegral_annularBox (F.lattice n) (F.radius n) (F.nonlinearity n) hn1.1 hn2 h' hh' z hz hEq R' J hn3
  have hbl := setIntegral_defectDensity_pullback_le_of_tendsto l F N₀ hF G hZ z hz hS R' J hR hRJ
  have hw : Continuous fun u => frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) (complexEmbedding u) * branchedCoverMetric.volumeDensity u :=
    ((continuous_defectDensity _ u1).comp continuous_complexEmbedding).mul continuous_volumeDensity
  have hdv : Continuous fun u => planarDefectDensity 1 3 branchedCoverMetric z u * branchedCoverMetric.volumeDensity u := u6.mul continuous_volumeDensity
  have hsub : threeHalvesPowPreimageAnnulus R' J ⊆ {u | ‖threeHalvesPow u‖ ≤ J} := fun u hu => hu.2.le
  have hle : ∫ u in threeHalvesPowPreimageAnnulus R' J, planarDefectDensity 1 3 branchedCoverMetric z u * branchedCoverMetric.volumeDensity u ≤
      ∫ u in threeHalvesPowPreimageAnnulus R' J, 2 * (frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) (complexEmbedding u) * branchedCoverMetric.volumeDensity u) := by
    refine setIntegral_mono_on (integrableOn_of_norm_threeHalvesPow_le hdv J _ hsub)
      ((integrableOn_of_norm_threeHalvesPow_le hw J _ hsub).const_mul 2) (measurableSet_threeHalvesPowPreimageAnnulus R' J) fun u hu => ?_
    have h1 : 1 < threeHalvesRadius (complexEmbedding u) := by rw [threeHalvesRadius_complexEmbedding]; linarith [hu.1]
    have := u5 (complexEmbedding u) h1
    rw [complexCoord_complexEmbedding] at this
    have hv := volumeDensity_pos u
    nlinarith
  rw [integral_const_mul] at hle
  linarith

end

end LimitDefectDensityBounds
end MonopoleEquations
