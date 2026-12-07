import MonopoleEquations.NeckMetricEstimates.LocalFrameSystem
import Mathlib
open scoped ContDiff Topology ENNReal
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
def intervalUnitCubeBox (a b : ℝ) : Set RealFourSpace := {u | u 0 ∈ Ioo a b ∧ u 1 ∈ Icc (0 : ℝ) 1 ∧ u 2 ∈ Icc (0 : ℝ) 1 ∧ u 3 ∈ Icc (0 : ℝ) 1}
def clampToBox (z : ℝ × (Fin 3 → ℝ)) : RealFourSpace :=
  WithLp.toLp 2 ![z.1, max 0 (min 1 (z.2 0)), max 0 (min 1 (z.2 1)), max 0 (min 1 (z.2 2))]

def MapVolumeLeOfAbsDetFderivLowerBound : Prop := ∀ (φ : RealFourSpace → RealFourSpace) (S : Set RealFourSpace) (g : RealFourSpace → ℝ) (c : ℝ), 0 < c → MeasurableSet S → InjOn φ S →
    (∀ u ∈ S, IsSmoothNear φ u) → (∀ u ∈ S, c ≤ |(fderiv ℝ φ u).det| * g (φ u)) →
    MeasurableSet (φ '' S) ∧ AEMeasurable φ (volume.restrict S) ∧
    Measure.map φ (volume.restrict S) ≤
      ENNReal.ofReal (1 / c) • (volume.restrict (φ '' S)).withDensity fun x => ENNReal.ofReal (g x)

theorem map_le_of_det_bound : MapVolumeLeOfAbsDetFderivLowerBound := by
  intro φ S g c hc hS hi hs hd
  have hda : ∀ u ∈ S, DifferentiableAt ℝ φ u := fun u hu =>
    ((hs u hu).self_of_nhds).differentiableAt (by simp)
  have hco : ContinuousOn φ S := fun u hu => (hda u hu).continuousAt.continuousWithinAt
  have hae : AEMeasurable φ (volume.restrict S) := hco.aemeasurable hS
  have him : MeasurableSet (φ '' S) := hS.image_of_continuousOn_injOn hco hi
  refine ⟨him, hae, Measure.le_iff.mpr fun T hT => ?_⟩
  obtain ⟨T', hT'⟩ : ∃ T' : Set RealFourSpace, T' = S ∩ φ ⁻¹' T := ⟨_, rfl⟩
  have hm' : MeasurableSet T' := by
    classical
    have : Measurable (S.piecewise φ fun _ => 0) := hco.measurable_piecewise continuousOn_const hS
    have e : T' = S ∩ (S.piecewise φ fun _ => 0) ⁻¹' T := by
      ext u; simp only [hT', mem_inter_iff, mem_preimage]
      exact and_congr_right fun hu => by rw [piecewise_eq_of_mem _ _ _ hu]
    rw [e]; exact hS.inter (this hT)
  have sub : T' ⊆ S := by rw [hT']; exact inter_subset_left
  have img : φ '' T' = T ∩ φ '' S := by
    rw [hT', image_inter_preimage, inter_comm]
  have cov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm'
    (fun u hu => (hda u (sub hu)).hasFDerivAt.hasFDerivWithinAt) (hi.mono sub) (fun x => ENNReal.ofReal (g x))
  rw [Measure.map_apply_of_aemeasurable hae hT, Measure.restrict_apply' hS, inter_comm, ← hT',
    Measure.smul_apply, withDensity_apply _ hT, Measure.restrict_restrict hT, ← img, cov, smul_eq_mul]
  have low : ENNReal.ofReal c * volume T' ≤
      ∫⁻ x in T', ENNReal.ofReal |(fderiv ℝ φ x).det| * ENNReal.ofReal (g (φ x)) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm' fun u hu => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hd u (sub hu))
  calc volume T' = ENNReal.ofReal (1 / c) * (ENNReal.ofReal c * volume T') := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hc.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

def IntervalCubeBoxMeasureProperties : Prop := ∀ a b : ℝ, Continuous clampToBox ∧ MeasurableSet (intervalUnitCubeBox a b) ∧
    (∀ h ∈ Ioo a b, ∀ y, clampToBox (h, y) ∈ intervalUnitCubeBox a b) ∧
    Measure.map clampToBox ((volume.restrict (Ioo a b)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) =
      volume.restrict (intervalUnitCubeBox a b) ∧ IsProbabilityMeasure (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))

theorem intervalUnitCubeBox_properties : IntervalCubeBoxMeasureProperties := by
  intro a b
  have cj : Continuous clampToBox := by
    unfold clampToBox
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have mb : MeasurableSet (intervalUnitCubeBox a b) := by
    unfold intervalUnitCubeBox
    have m : ∀ i, Measurable fun u : RealFourSpace => u i := fun i => by fun_prop
    exact (m 0 measurableSet_Ioo).inter ((m 1 measurableSet_Icc).inter ((m 2 measurableSet_Icc).inter
      (m 3 measurableSet_Icc)))
  refine ⟨cj, mb, fun h hh y => ?_, ?_, ⟨by simp [Real.volume_Icc_pi]⟩⟩
  · refine ⟨hh, ?_, ?_, ?_⟩ <;> simp [clampToBox]
  · let j0 : ℝ × (Fin 3 → ℝ) → RealFourSpace := fun z => WithLp.toLp 2 ![z.1, z.2 0, z.2 1, z.2 2]
    have mp : MeasurePreserving j0 volume volume := by
      have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
      have h2 := (PiLp.volume_preserving_toLp (Fin 4)).comp h1
      have e : j0 = (WithLp.toLp 2 : (Fin 4 → ℝ) → RealFourSpace) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm := by
        funext z
        ext i
        fin_cases i <;> simp [j0, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] <;> rfl
      rw [e]
      exact h2
    have pre : j0 ⁻¹' intervalUnitCubeBox a b = Ioo a b ×ˢ Icc (0 : Fin 3 → ℝ) 1 := by
      ext z
      simp only [intervalUnitCubeBox, j0, mem_preimage, mem_ofPred_eq, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
      simp
      tauto
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← pre]
    have ae : clampToBox =ᵐ[volume.restrict (j0 ⁻¹' intervalUnitCubeBox a b)] j0 := by
      refine (ae_restrict_iff' (mp.measurable mb)).mpr (Filter.Eventually.of_forall fun z hz => ?_)
      obtain ⟨-, h1, h2, h3⟩ := hz
      simp [j0] at h1 h2 h3
      simp [clampToBox, j0, h1, h2, h3]
    rw [Measure.map_congr ae]
    exact (mp.restrict_preimage mb).map_eq
end MonopoleEquations
