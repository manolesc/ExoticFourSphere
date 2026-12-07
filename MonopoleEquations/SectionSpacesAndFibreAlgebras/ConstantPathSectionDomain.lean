import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConstantPathCongruence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConstantPathJetNormConvergence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantPathDegree

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def constPath (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (A₀ : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A₀) : DeformationPath B where
  metric := fun _ => M
  coupling := fun _ => c
  perturbation := fun _ => 0
  referencePotential := fun _ => A₀
  isSmoothFamily_metric := fun a => (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  contDiff_coupling := contDiff_const
  contDiffOn_perturbation := fun _ => contDiffOn_const
  isSmoothSection_perturbation := fun _ => ⟨fun _ => contDiffOn_const, fun a b x _ => by simp⟩
  adjointAction_perturbation_eq := fun t a x g _ => by simp
  contDiffOn_referencePotential := fun a => (hA.smooth a).comp contDiff_snd.contDiffOn (fun z hz => hz.2)
  isConnection_referencePotential := fun _ => hA

def sectionDomain (𝒟 : DeformationPath B) (O : Set (Configuration 𝒜 r s V)) : Set (ℝ × B.configCocycle.smoothSections) :=
  {z | ∃ c' ∈ O, 𝒜.EqOnTargets c'.potential (𝒟.configuration z.1 z.2.1).potential ∧ 𝒜.EqOnTargets c'.matterField (𝒟.configuration z.1 z.2.1).matterField}

variable (hP : P.IsQuaternionicUnitary) {M : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {A₀ : Fin 𝒜.numCharts → GaugePotential r s} {hA : M.IsConnection A₀}
  {J : Set ℝ} (ℛ : OrientedCompletedRealization (constPath M c A₀ hA) J)
include hP ℛ

theorem isSmoothConfiguration_constPath_configuration [Fact GeometricSystemCorrespondence] (u : B.configCocycle.smoothSections) : M.IsSmoothConfiguration ((constPath M c A₀ hA).configuration 0 u.1) :=
  ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B _ ℛ.scaledSystem ℛ.isGeometric 0).1 u

theorem mem_sectionDomain_iff [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] {O : Set (Configuration 𝒜 r s V)} (hD : M.IsAdmissibleDomain O)
    (t : ℝ) (u : B.configCocycle.smoothSections) : (t, u) ∈ sectionDomain (constPath M c A₀ hA) O ↔ (constPath M c A₀ hA).configuration 0 u.1 ∈ O := by
  constructor
  · rintro ⟨c', hc', h1, h2⟩
    have hGA := (@Fact.out HasGaugeActionLaws _) M c hP
    have hc : M.IsSmoothConfiguration c' := isSmoothConfiguration_congr hP M (isSmoothConfiguration_constPath_configuration hP ℛ u) (fun a x hx => (h1 a hx).symm)
      (fun a x hx => (h2 a hx).symm)
    have hg : M.IsGaugeEquivalent c' ((constPath M c A₀ hA).configuration 0 u.1) :=
      ⟨fun _ _ => 1, hGA.isGaugeTransformation_one, by rw [hGA.gaugeTransform_one]; exact fun a x hx => (h1 a hx).symm,
        by rw [hGA.gaugeTransform_one]; exact fun a x hx => (h2 a hx).symm⟩
    exact (hD.mem_of_isGaugeEquivalent 0 c' _ ⟨mem_univ _, hc'⟩ hc hg).2
  · intro h
    exact ⟨_, h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

omit hP ℛ in
theorem norm_orthogonalSumFst_le_one {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] : ‖orthogonalSumFst W₁ W₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by
    rw [one_mul]; exact WithLp.norm_fst_le _ p)

omit hP ℛ in
theorem norm_orthogonalSumSnd_le_one {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] : ‖orthogonalSumSnd W₁ W₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by
    rw [one_mul]; exact WithLp.norm_snd_le _ p)

omit hP ℛ in
theorem contDiffAt_section_of_mem_chartTarget (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ContDiffAt ℝ ∞ (u.1 a) x :=
  (u.2.1.1 a).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)

omit hP ℛ in
theorem constPath_configuration_sub_potential (u u' : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) :
    ((constPath M c A₀ hA).configuration 0 u'.1).potential a - ((constPath M c A₀ hA).configuration 0 u.1).potential a =
      fun y => orthogonalSumFst _ _ ((u'.1 a - u.1 a) y) := by
  funext y; simp [DeformationPath.configuration, constPath, orthogonalSumFst]

omit hP ℛ in
theorem constPath_configuration_sub_matterField (u u' : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) :
    ((constPath M c A₀ hA).configuration 0 u'.1).matterField a - ((constPath M c A₀ hA).configuration 0 u.1).matterField a =
      fun y => orthogonalSumSnd _ _ ((u'.1 a - u.1 a) y) := by
  funext y; simp [DeformationPath.configuration, constPath, orthogonalSumSnd]

theorem isAdmissibleDomain_sectionDomain [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] {O : Set (Configuration 𝒜 r s V)} (hD : M.IsAdmissibleDomain O) :
    (constPath M c A₀ hA).IsAdmissibleDomain (sectionDomain (constPath M c A₀ hA) O) := by
  refine ⟨fun t u u' hu hg => ?_, fun z hz => ?_⟩
  · rw [mem_sectionDomain_iff hP ℛ hD] at hu ⊢
    exact (hD.mem_of_isGaugeEquivalent 0 _ _ ⟨mem_univ _, hu⟩ (isSmoothConfiguration_constPath_configuration hP ℛ u) hg).2
  · obtain ⟨t, u⟩ := z
    rw [mem_sectionDomain_iff hP ℛ hD] at hz
    obtain ⟨K, ε, hε, H⟩ := hD.exists_nhds_subset (0, _) ⟨mem_univ _, hz⟩ (isSmoothConfiguration_constPath_configuration hP ℛ u)
    refine ⟨K, ε, hε, fun z' _ hj => ?_⟩
    obtain ⟨t', u'⟩ := z'
    rw [mem_sectionDomain_iff hP ℛ hD]
    refine (H (0, (constPath M c A₀ hA).configuration 0 u'.1) (isSmoothConfiguration_constPath_configuration hP ℛ u') (by simpa using hε)
      (fun a x hx => ⟨?_, ?_⟩)).2
    · have hx' := K.subset_chartTarget a hx
      have hf : ContDiffAt ℝ ∞ (u'.1 a - u.1 a) x := (contDiffAt_section_of_mem_chartTarget u' a hx').sub (contDiffAt_section_of_mem_chartTarget u a hx')
      have h1 : jetNormSq 1 (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ((u'.1 a - u.1 a) y)) x ≤ jetNormSq 1 (u'.1 a - u.1 a) x :=
        jetNormSq_comp_le_of_norm_le_one (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) norm_orthogonalSumFst_le_one hf 1
      have h2 : jetNormSq 1 (u'.1 a - u.1 a) x < ε := hj a x hx
      have h3 := h1.trans_lt h2
      rw [← constPath_configuration_sub_potential] at h3
      exact h3
    · have hx' := K.subset_chartTarget a hx
      have hf : ContDiffAt ℝ ∞ (u'.1 a - u.1 a) x := (contDiffAt_section_of_mem_chartTarget u' a hx').sub (contDiffAt_section_of_mem_chartTarget u a hx')
      have h1 : jetNormSq 1 (fun y => orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ((u'.1 a - u.1 a) y)) x ≤ jetNormSq 1 (u'.1 a - u.1 a) x :=
        jetNormSq_comp_le_of_norm_le_one (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) norm_orthogonalSumSnd_le_one hf 1
      have h2 : jetNormSq 1 (u'.1 a - u.1 a) x < ε := hj a x hx
      have h3 := h1.trans_lt h2
      rw [← constPath_configuration_sub_matterField] at h3
      exact h3

theorem isSolutionInDomain_constPath_iff [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] {O : Set (Configuration 𝒜 r s V)} (hD : M.IsAdmissibleDomain O)
    (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (constPath M c A₀ hA).IsSolutionInDomain (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) (t, u) ↔
      (constPath M c A₀ hA).configuration 0 u.1 ∈ O ∧ M.IsPerturbedSolution c 0 N ((constPath M c A₀ hA).configuration 0 u.1) :=
  and_congr (mem_sectionDomain_iff hP ℛ hD t u) Iff.rfl

end ConstantPathDegree
end MonopoleEquations
