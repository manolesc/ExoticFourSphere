import MonopoleEquations.BundlePairOrientation.ImaginarySectionOfCoefficients
open scoped Quaternion Topology ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace UnitSectionBadParameters

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

def badParameters (κ κ' : TransitionCocycle 𝒜 ℍ) (g : 𝒜.LocalFamily ℍ) (χ : 𝒜.LocalFamily ℝ) (a : Fin 𝒜.numCharts) (z : ChartPointWithOtherPairs 𝒜.numCharts a) : ChartVectorPairs 𝒜.numCharts :=
  fun c => if h : c = a then
    (imCoordsCLM ((χ a z.1)⁻¹ • -sectionFromOtherCharts κ' χ a (fun c => (z.2 c).1) z.1),
     imCoordsCLM ((χ a z.1)⁻¹ • (-((g a z.1).re)⁻¹ • imCLM (g a z.1) - sectionFromOtherCharts κ χ a (fun c => (z.2 c).2) z.1)))
  else z.2 ⟨c, h⟩

def badParametersDomain (g : 𝒜.LocalFamily ℍ) (χ : 𝒜.LocalFamily ℝ) (a : Fin 𝒜.numCharts) : Set (ChartPointWithOtherPairs 𝒜.numCharts a) :=
  Prod.fst ⁻¹' (𝒜.chartTarget a ∩ (fun y => (χ a y, (g a y).re)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})

theorem isOpen_badParametersDomain {κ : TransitionCocycle 𝒜 ℍ} {g : 𝒜.LocalFamily ℍ} (hg : κ.IsUnitSection g) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (a : Fin 𝒜.numCharts) : IsOpen (badParametersDomain g χ a) := by
  refine IsOpen.preimage continuous_fst ?_
  refine ContinuousOn.isOpen_inter_preimage ?_ (𝒜.chart a).open_target ?_
  · exact (hχ.contDiff a).continuous.continuousOn.prodMk
      (reCLM.continuous.comp_continuousOn (hg.1.1 a).continuousOn)
  · exact (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)

theorem contDiffOn_sectionFromOtherCharts [Fact ExtensionByZeroProperties] {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsOrthogonalCocycle) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (a : Fin 𝒜.numCharts) (S : Set (ChartPointWithOtherPairs 𝒜.numCharts a)) (hS : ∀ z ∈ S, z.1 ∈ 𝒜.chartTarget a)
    (f : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → (Fin 3 → ℝ)) (hf : ContDiff ℝ 1 f) :
    ContDiffOn ℝ 1 (fun z : ChartPointWithOtherPairs 𝒜.numCharts a => sectionFromOtherCharts κ χ a (fun c => f (z.2 c)) z.1) S := by
  unfold sectionFromOtherCharts
  refine ContDiffOn.sum fun c _ => ContDiffOn.sum fun j _ => ContDiffOn.fun_smul ?_ ?_
  · exact ((contDiff_apply ℝ ℝ j).comp (hf.comp ((contDiff_apply ℝ _ c).comp contDiff_snd))).contDiffOn
  · exact (((extendedImaginaryBasis_mem_and_eq_on_chart hκ hχ c j).1.1.1 a).of_le one_le_top).comp contDiff_fst.contDiffOn
      (fun z hz => hS z hz)

theorem contDiffOn_badParameters [Fact ExtensionByZeroProperties] {κ κ' : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {g : 𝒜.LocalFamily ℍ}
    (hg : κ.IsUnitSection g) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ 1 (badParameters κ κ' g χ a) (badParametersDomain g χ a) := by
  have hU : ∀ z ∈ badParametersDomain g χ a, z.1 ∈ 𝒜.chartTarget a := fun z hz => hz.1
  have hχs : ContDiffOn ℝ 1 (fun z : ChartPointWithOtherPairs 𝒜.numCharts a => (χ a z.1)⁻¹) (badParametersDomain g χ a) :=
    (((hχ.contDiff a).of_le one_le_top).comp contDiff_fst).contDiffOn.fun_inv fun z hz => hz.2.1
  have hgs : ContDiffOn ℝ 1 (fun z : ChartPointWithOtherPairs 𝒜.numCharts a => g a z.1) (badParametersDomain g χ a) :=
    ((hg.1.1 a).of_le one_le_top).comp contDiff_fst.contDiffOn hU
  have hres : ContDiffOn ℝ 1 (fun z : ChartPointWithOtherPairs 𝒜.numCharts a => ((g a z.1).re)⁻¹) (badParametersDomain g χ a) :=
    (reCLM.contDiff.comp_contDiffOn hgs).fun_inv fun z hz => hz.2.2
  refine contDiffOn_pi.2 fun c => ?_
  by_cases h : c = a
  · subst h
    simp only [badParameters, dite_true]
    refine ContDiffOn.prodMk ?_ ?_
    · exact imCoordsCLM.contDiff.comp_contDiffOn (hχs.fun_smul (contDiffOn_sectionFromOtherCharts hκ' hχ c _ hU Prod.fst contDiff_fst).neg)
    · exact imCoordsCLM.contDiff.comp_contDiffOn (hχs.fun_smul ((hres.neg.fun_smul
        (imCLM.contDiff.comp_contDiffOn hgs)).sub (contDiffOn_sectionFromOtherCharts hκ hχ c _ hU Prod.snd contDiff_snd)))
  · simp only [badParameters, h, dite_false]
    exact ((contDiff_apply ℝ _ (⟨c, h⟩ : {c // c ≠ a})).comp contDiff_snd).contDiffOn

theorem mem_image_badParameters [Fact ExtensionByZeroProperties] {κ κ' : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) (hκ' : κ'.IsUnitConjugation) {g : 𝒜.LocalFamily ℍ}
    (hg : κ.IsUnitSection g) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ) (ε : ChartVectorPairs 𝒜.numCharts) (a : Fin 𝒜.numCharts) (y : RealFourSpace)
    (hy : y ∈ 𝒜.chartTarget a) (hχ0 : χ a y ≠ 0) (hw : sectionOfCoeffs κ' χ (fun c => (ε c).1) a y = 0) (c : ℝ)
    (hc : g a y * (1 + sectionOfCoeffs κ χ (fun c => (ε c).2) a y) = c) :
    ε ∈ badParameters κ κ' g χ a '' badParametersDomain g χ a := by
  obtain ⟨hre, hη⟩ := re_ne_zero_and_eq_of_mul_one_add_eq_coe (hg.2 a y hy) (sectionOfCoeffs_re hκ χ _ a y) hc
  rw [sectionOfCoeffs_eq_smul_ofImCoords_add hκ'.1 hχ _ a y hy] at hw
  rw [sectionOfCoeffs_eq_smul_ofImCoords_add hκ.1 hχ _ a y hy] at hη
  refine ⟨(y, fun c => ε c), ⟨hy, hχ0, hre⟩, ?_⟩
  funext c
  by_cases h : c = a
  · subst h
    have e1 : ofImCoords (ε c).1 = (χ c y)⁻¹ • -sectionFromOtherCharts κ' χ c (fun d => (ε d).1) y := by
      rw [eq_inv_smul_iff₀ hχ0]; exact eq_neg_of_add_eq_zero_left hw
    have e2 : ofImCoords (ε c).2 = (χ c y)⁻¹ • (-((g c y).re)⁻¹ • imCLM (g c y) -
        sectionFromOtherCharts κ χ c (fun d => (ε d).2) y) := by
      rw [eq_inv_smul_iff₀ hχ0, ← hη]; abel
    simp only [badParameters, dite_true]
    rw [← e1, ← e2, imCoordsCLM_ofImCoords, imCoordsCLM_ofImCoords]
  · simp only [badParameters, h, dite_false]

theorem exists_overlap_cutoff_ne_zero {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ) (b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget b) :
    ∃ a, x ∈ 𝒜.overlap b a ∧ χ a (𝒜.transition b a x) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have h := hχ.sum_sq_eq_one b x hx
  rw [Finset.sum_eq_zero] at h
  · exact zero_ne_one h
  intro a _
  unfold TransitionCocycle.extendByZero
  split_ifs with h'
  · simp [TransitionCocycle.trivial, hcon a h']
  · simp

end
end UnitSectionBadParameters

theorem imaginaryPerturbationAvoidsNonpos [Fact AtlasShrinkingExists] [Fact ExtensionByZeroProperties] : ImaginaryPerturbationAvoidsNonpos := by
  intro X _ _ _ _ _ _ _ 𝒜 κ κ' g hκ hκ' hg
  obtain ⟨χ, hχ⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).1
  obtain ⟨ε, hε⟩ := UnitSectionBadParameters.exists_chartVectorPairs_not_mem_image 𝒜.numCharts (UnitSectionBadParameters.badParametersDomain g χ) (UnitSectionBadParameters.badParameters κ κ' g χ)
    (UnitSectionBadParameters.isOpen_badParametersDomain hg hχ) (UnitSectionBadParameters.contDiffOn_badParameters hκ.1 hκ'.1 hg hχ)
  refine ⟨UnitSectionBadParameters.sectionOfCoeffs κ' χ (fun c => (ε c).1), UnitSectionBadParameters.sectionOfCoeffs κ χ (fun c => (ε c).2),
    UnitSectionBadParameters.sectionOfCoeffs_isImaginarySection hκ' hχ _, UnitSectionBadParameters.sectionOfCoeffs_isImaginarySection hκ hχ _, ?_⟩
  intro b x hx hw c _ hc
  obtain ⟨a, hxa, hχa⟩ := UnitSectionBadParameters.exists_overlap_cutoff_ne_zero hχ b x hx
  have hsh := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.2.2 b a
  have hy : 𝒜.transition b a x ∈ 𝒜.chartTarget a := (hsh.2.2.1 hxa).1
  apply hε a
  refine UnitSectionBadParameters.mem_image_badParameters hκ hκ' hg hχ ε a _ hy hχa ?_ c ?_
  · have h1 := (UnitSectionBadParameters.sectionOfCoeffs_mem_smoothSections hκ'.1 hχ (fun c => (ε c).1)).1.2 b a x hxa
    rw [hw] at h1
    have h2 := hκ'.1.norm_apply_eq b a x hxa (UnitSectionBadParameters.sectionOfCoeffs κ' χ (fun c => (ε c).1) a (𝒜.transition b a x))
    rw [← h1, norm_zero] at h2
    exact norm_eq_zero.1 h2.symm
  · obtain ⟨p, hp, hpq⟩ := hκ.2 b a x hxa
    have h1 := (UnitSectionBadParameters.sectionOfCoeffs_mem_smoothSections hκ.1 hχ (fun c => (ε c).2)).1.2 b a x hxa
    have h2 := hg.1.2 b a x hxa
    rw [h1, h2, hpq, hpq, UnitSectionBadParameters.conj_mul_one_add_conj_eq_conj_mul hp] at hc
    exact UnitSectionBadParameters.eq_coe_of_mul_mul_star_eq_coe hp hc

instance instFactImaginaryPerturbationAvoidsNonpos [Fact AtlasShrinkingExists] [Fact ExtensionByZeroProperties] : Fact ImaginaryPerturbationAvoidsNonpos :=
  ⟨imaginaryPerturbationAvoidsNonpos⟩

end MonopoleEquations
