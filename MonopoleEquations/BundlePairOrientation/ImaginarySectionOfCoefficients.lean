import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.BundlePairOrientation.UnitSectionBadParameterDimension
import MonopoleEquations.BundlePairOrientation.ImaginaryQuaternionCoordinates
open scoped Quaternion Topology ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace UnitSectionBadParameters

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem one_le_top : (1 : WithTop ℕ∞) ≤ ∞ := by simp

def extendedImaginaryBasis (κ : TransitionCocycle 𝒜 ℍ) (χ : 𝒜.LocalFamily ℝ) (c : Fin 𝒜.numCharts) (j : Fin 3) : 𝒜.LocalFamily ℍ :=
  κ.extendByZero c (fun y => χ c y • imaginaryQuaternionBasis j)

def sectionOfCoeffs (κ : TransitionCocycle 𝒜 ℍ) (χ : 𝒜.LocalFamily ℝ) (v : Fin 𝒜.numCharts → Fin 3 → ℝ) : 𝒜.LocalFamily ℍ :=
  ∑ c, ∑ j, v c j • extendedImaginaryBasis κ χ c j

theorem sectionOfCoeffs_apply (κ : TransitionCocycle 𝒜 ℍ) (χ : 𝒜.LocalFamily ℝ) (v : Fin 𝒜.numCharts → Fin 3 → ℝ) (b : Fin 𝒜.numCharts) (x : RealFourSpace) :
    sectionOfCoeffs κ χ v b x = ∑ c, ∑ j, v c j • extendedImaginaryBasis κ χ c j b x := by
  simp only [sectionOfCoeffs, Finset.sum_apply, Pi.smul_apply]

theorem extendedImaginaryBasis_mem_and_eq_on_chart [Fact ExtensionByZeroProperties] {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsOrthogonalCocycle) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (c : Fin 𝒜.numCharts) (j : Fin 3) : extendedImaginaryBasis κ χ c j ∈ κ.smoothSections ∧ ∀ x ∈ 𝒜.chartTarget c, extendedImaginaryBasis κ χ c j c x = χ c x • imaginaryQuaternionBasis j :=
  ((Fact.out : ExtensionByZeroProperties) X 𝒜 ℍ κ hκ c (tsupport (χ c)) (hχ.hasCompactSupport c) (hχ.tsupport_subset c)).1 _
    ((hχ.contDiff c).smul contDiff_const) (tsupport_smul_subset_left _ _)

theorem sectionOfCoeffs_mem_smoothSections [Fact ExtensionByZeroProperties] {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsOrthogonalCocycle) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (v : Fin 𝒜.numCharts → Fin 3 → ℝ) : sectionOfCoeffs κ χ v ∈ κ.smoothSections :=
  Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (extendedImaginaryBasis_mem_and_eq_on_chart hκ hχ c j).1

theorem imaginaryQuaternionBasis_re (j : Fin 3) : (imaginaryQuaternionBasis j).re = 0 := by
  fin_cases j <;> simp [imaginaryQuaternionBasis]

theorem extendedImaginaryBasis_re {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) (χ : 𝒜.LocalFamily ℝ) (c : Fin 𝒜.numCharts) (j : Fin 3) (b : Fin 𝒜.numCharts)
    (x : RealFourSpace) : (extendedImaginaryBasis κ χ c j b x).re = 0 := by
  unfold extendedImaginaryBasis TransitionCocycle.extendByZero
  split_ifs with h
  · obtain ⟨p, hp, hpq⟩ := hκ.2 b c x h
    rw [hpq]
    exact re_mul_mul_star_eq_zero_of_norm_eq_one hp (by rw [Quaternion.re_smul, imaginaryQuaternionBasis_re, smul_zero])
  · simp

theorem sectionOfCoeffs_re {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) (χ : 𝒜.LocalFamily ℝ) (v : Fin 𝒜.numCharts → Fin 3 → ℝ) (b : Fin 𝒜.numCharts)
    (x : RealFourSpace) : (sectionOfCoeffs κ χ v b x).re = 0 := by
  rw [sectionOfCoeffs_apply]
  change reCLM _ = 0
  simp only [map_sum, map_smul, reCLM_apply, extendedImaginaryBasis_re hκ, smul_zero, Finset.sum_const_zero]

theorem sectionOfCoeffs_isImaginarySection [Fact ExtensionByZeroProperties] {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (v : Fin 𝒜.numCharts → Fin 3 → ℝ) : κ.IsImaginarySection (sectionOfCoeffs κ χ v) :=
  ⟨(sectionOfCoeffs_mem_smoothSections hκ.1 hχ v).1, fun b x _ => sectionOfCoeffs_re hκ χ v b x⟩

def sectionFromOtherCharts (κ : TransitionCocycle 𝒜 ℍ) (χ : 𝒜.LocalFamily ℝ) (a : Fin 𝒜.numCharts) (ρ : {c // c ≠ a} → Fin 3 → ℝ) (y : RealFourSpace) : ℍ :=
  ∑ c : {c // c ≠ a}, ∑ j, ρ c j • extendedImaginaryBasis κ χ c j a y

theorem sectionOfCoeffs_eq_smul_ofImCoords_add [Fact ExtensionByZeroProperties] {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsOrthogonalCocycle) {χ : 𝒜.LocalFamily ℝ} (hχ : IsSquarePartitionOfUnity 𝒜 χ)
    (v : Fin 𝒜.numCharts → Fin 3 → ℝ) (a : Fin 𝒜.numCharts) (y : RealFourSpace) (hy : y ∈ 𝒜.chartTarget a) :
    sectionOfCoeffs κ χ v a y = χ a y • ofImCoords (v a) + sectionFromOtherCharts κ χ a (fun c => v c) y := by
  rw [sectionOfCoeffs_apply, Fintype.sum_eq_add_sum_subtype_ne _ a]
  congr 1
  simp_rw [(extendedImaginaryBasis_mem_and_eq_on_chart hκ hχ a _).2 y hy]
  rw [← sum_smul_imaginaryQuaternionBasis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

end
end UnitSectionBadParameters
end MonopoleEquations
