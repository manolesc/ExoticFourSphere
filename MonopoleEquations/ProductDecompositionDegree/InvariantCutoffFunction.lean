import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace HalfSmoothTransition

def halfSmoothTransition (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

lemma contDiff_halfSmoothTransition : ContDiff ℝ ∞ halfSmoothTransition :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma halfSmoothTransition_one : halfSmoothTransition 1 = 1 := by
  unfold halfSmoothTransition; norm_num

lemma halfSmoothTransition_eq_zero_of_le {s : ℝ} (h : s ≤ 1 / 2) : halfSmoothTransition s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma isFiniteRankLimit_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

end HalfSmoothTransition

open HalfSmoothTransition in
theorem existsInvariantCutoff_of_existsEquivariantCutoffPerturbation [Fact ExistsEquivariantCutoffPerturbation] [Fact ConstraintExtensionIsAdmissible] : ExistsInvariantCutoff := by
  intro X _ _ _ Y _ _ _ L _ _ _ L' _ _ _ G _ 𝒢 hV hA z₀ hz₀ N₀ hN₀
  have hE := (Fact.out : ConstraintExtensionIsAdmissible) X Y L L' G 𝒢 hV 1 (fun _ _ => (0 : Y)) (fun _ _ => (0 : RealCoordinateSpace 1)) univ
    ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
    ⟨contDiffOn_const, fun t x g _ => (map_zero _).symm, fun t x _ => by
      show IsFiniteRankLimit (fderiv ℝ (fun _ : X => (0 : Y)) x)
      rw [fderiv_const_apply]; exact isFiniteRankLimit_zero⟩
    contDiffOn_const (fun _ _ _ _ => rfl)
  obtain ⟨hV', hA'', -⟩ := hE
  have hA' := hA'' hA
  set 𝒢' := 𝒢.perturbAndAugment (fun _ _ => (0 : Y)) (fun _ _ => (0 : RealCoordinateSpace 1)) univ with h𝒢'
  have hZ : ∀ z, z ∈ 𝒢.zeroSet → z ∈ 𝒢'.zeroSet := by
    intro z hz
    refine ⟨⟨hz.1, trivial⟩, ?_⟩
    show (𝒢.fieldEquation z.1 z.2 + 0, (0 : RealCoordinateSpace 1)) = 0
    rw [hz.2, add_zero]; rfl
  obtain ⟨σ, O, hO, hOΩ, hZO, hP, hσ0, hσN⟩ :=
    (Fact.out : ExistsEquivariantCutoffPerturbation) X (Y × RealCoordinateSpace 1) L L' G 𝒢' hV' hA' z₀ (hZ z₀ hz₀) N₀ hN₀ ((0 : Y), unitVector)
  set f : ℝ × X → ℝ := fun z => (σ z.1 z.2).2 0 with hf
  have hfs : ContDiffOn ℝ ∞ f O := by
    have := ((EuclideanSpace.proj (0 : Fin 1) : RealCoordinateSpace 1 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ Y (RealCoordinateSpace 1))).contDiff.comp_contDiffOn hP.contDiffOn
    exact this
  refine ⟨fun z => halfSmoothTransition (f z), O, hO, fun z hz => (hOΩ hz).1, fun z hz => hZO (hZ z hz),
    contDiff_halfSmoothTransition.comp_contDiffOn hfs, ?_, ?_, ?_⟩
  · intro t x g hz
    have h := hP.apply_action_eq t x g hz
    show halfSmoothTransition ((σ t (𝒢'.action t g x)).2 0) = halfSmoothTransition ((σ t x).2 0)
    rw [h]; rfl
  · show halfSmoothTransition ((σ z₀.1 z₀.2).2 0) = 1
    rw [hσ0]
    show halfSmoothTransition ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : RealCoordinateSpace 1) 0) = 1
    rw [PiLp.single_apply, if_pos rfl, halfSmoothTransition_one]
  · intro z hz
    by_cases h : f z = 0
    · right
      have hc : ContinuousAt f z := hfs.continuousOn.continuousAt (hO.1.mem_nhds hz)
      have hlt : f z < 1 / 2 := by rw [h]; norm_num
      exact (hc.eventually (Iio_mem_nhds hlt)).mono fun z' h' => halfSmoothTransition_eq_zero_of_le (le_of_lt h')
    · left
      apply hσN z hz
      intro h0
      apply h
      show (σ z.1 z.2).2 0 = 0
      rw [h0]; rfl

instance instFactExistsInvariantCutoff [Fact ExistsEquivariantCutoffPerturbation] [Fact ConstraintExtensionIsAdmissible] : Fact ExistsInvariantCutoff :=
  ⟨existsInvariantCutoff_of_existsEquivariantCutoffPerturbation⟩

end MonopoleEquations
