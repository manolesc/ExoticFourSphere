import MonopoleEquations.RoundFourSphere.FramedFieldStrengthUnderSimilarity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityOrbitCurves
variable {r s : ℕ}

theorem exists_isSmoothCurve_translation [Fact SimilarityPullbackCurves] [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact SimilarityPullbackLaws] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    (hc : v.IsCentred) (i : Fin 4) : ∃ δ : ℝ, δ ≠ 0 ∧ ∃ w, v.IsSmoothCurve w ∧
      HasDerivAt (fun t => (w t).centreAndScale) ((-v.energy * δ) • EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) 0 ∧
      ∀ p : RealFourSpace, p ≠ 0 → ∀ a α, DifferentiableAt ℝ (fun t => (w t).framedAntiSelfDualFieldStrength p a α) 0 := by
  obtain ⟨ε, hε, hsym⟩ := (Fact.out : SimilarityPullbackCurves) r s v hv
  set e : RealFourSpace := EuclideanSpace.single i (1 : ℝ) with he
  have hne : ‖e‖ = 1 := by simp [e]
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hc' : ContDiff ℝ ∞ (fun t : ℝ => (δ * Real.sin t) • e) :=
    (contDiff_const.mul Real.contDiff_sin).smul contDiff_const
  have hb : ∀ t : ℝ, ‖(δ * Real.sin t) • e‖ < ε ∧ ‖(fun _ : ℝ => (1 : ℍ)) t - 1‖ < ε := by
    intro t
    refine ⟨?_, by simpa using hε⟩
    rw [norm_smul, hne, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
    have := Real.abs_sin_le_one t
    nlinarith
  obtain ⟨w, u, hw, hwt⟩ := hsym (fun t => (δ * Real.sin t) • e) (fun _ => 1) hc' contDiff_const
    (by simp) rfl hb
  have h1 : HasDerivAt (fun t : ℝ => (δ * Real.sin t) • e) ((δ * Real.cos 0) • e) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul δ).smul_const e
  refine ⟨δ, hδ0.ne', w, hw, ?_, ?_⟩
  · have hcen : (fun t => (w t).centreAndScale) = fun t =>
        (-v.energy • ((δ * Real.sin t) • e), v.energy * ‖(δ * Real.sin t) • e‖ ^ 2) :=
      funext fun t => centreAndScale_of_translation hv hc (hwt t).1 (hwt t).2.1
    rw [hcen]
    have := (h1.const_smul (-v.energy)).prodMk ((h1.norm_sq).const_mul v.energy)
    convert this using 1 <;> simp [smul_smul]
  · intro p hp a α
    have hM : DifferentiableAt ℝ (fun t => quaternionAffineMap ((δ * Real.sin t) • e) 1 p) 0 := by
      simp only [quaternionAffineMap_one]
      exact h1.differentiableAt.add_const p
    have h0 : leftRightMulCLM 1 1 (‖p‖⁻¹ • p) ≠ 0 := by
      rw [leftRightMulCLM_one_one]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) hp
    exact differentiableAt_framedAntiSelfDualFieldStrength_of_similarity hv contDiff_const hwt hp a α hM (differentiableAt_const _) h0

theorem exists_isSmoothCurve_dilation [Fact SimilarityPullbackCurves] [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact SimilarityPullbackLaws] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    (hc : v.IsCentred) : ∃ δ : ℝ, δ ≠ 0 ∧ ∃ w, v.IsSmoothCurve w ∧
      HasDerivAt (fun t => (w t).centreAndScale) ((0 : RealFourSpace), -2 * v.energy * δ) 0 ∧
      ∀ p : RealFourSpace, p ≠ 0 → ∀ a α, DifferentiableAt ℝ (fun t => (w t).framedAntiSelfDualFieldStrength p a α) 0 := by
  obtain ⟨ε, hε, hsym⟩ := (Fact.out : SimilarityPullbackCurves) r s v hv
  set δ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by have := min_le_left ε 1; linarith
  have hδ1 : δ < 1 := by have := min_le_right ε 1; linarith
  set L : ℝ → ℝ := fun t => 1 + δ * Real.sin t with hL
  have hLpos : ∀ t, 0 < L t := by
    intro t
    have := Real.neg_one_le_sin t
    simp only [hL]; nlinarith
  have hq : ContDiff ℝ ∞ (fun t => L t • (1 : ℍ)) :=
    (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).smul contDiff_const
  have hb : ∀ t : ℝ, ‖(fun _ : ℝ => (0 : RealFourSpace)) t‖ < ε ∧ ‖L t • (1 : ℍ) - 1‖ < ε := by
    intro t
    refine ⟨by simpa using hε, ?_⟩
    simp only [hL, add_smul, one_smul, add_sub_cancel_left]
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
    have := Real.abs_sin_le_one t
    nlinarith
  obtain ⟨w, u, hw, hwt⟩ := hsym (fun _ => 0) (fun t => L t • (1 : ℍ)) contDiff_const hq rfl
    (by simp [hL]) hb
  have hLd : HasDerivAt L (δ * Real.cos 0) 0 := ((Real.hasDerivAt_sin 0).const_mul δ).const_add 1
  refine ⟨δ, hδ0.ne', w, hw, ?_, ?_⟩
  · have hcen : (fun t => (w t).centreAndScale) = fun t => ((0 : RealFourSpace), v.energy * (L t)⁻¹ ^ 2 - v.energy) :=
      funext fun t => centreAndScale_of_dilation hv hc (hLpos t) (hwt t).1 (hwt t).2.1
    rw [hcen]
    have hI := (hLd.inv (by simp [hL])).pow 2
    have := (hasDerivAt_const (0 : ℝ) (0 : RealFourSpace)).prodMk ((hI.const_mul v.energy).sub_const v.energy)
    have hL0 : L 0 = 1 := by simp [hL]
    convert this using 1 <;> simp [hL0, Pi.inv_apply] <;> ring
  · intro p hp a α
    have hM : DifferentiableAt ℝ (fun t => quaternionAffineMap ((fun _ => (0 : RealFourSpace)) t) (L t • (1 : ℍ)) p) 0 := by
      simp only [quaternionAffineMap, leftRightMulCLM_smul_one_one, zero_add, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact hLd.differentiableAt.smul_const p
    have hΘ : DifferentiableAt ℝ (fun t => leftRightMulCLM (L t • (1 : ℍ)) 1 (‖p‖⁻¹ • p)) 0 := by
      simp only [leftRightMulCLM_smul_one_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
      exact hLd.differentiableAt.smul_const _
    have h0 : leftRightMulCLM (L 0 • (1 : ℍ)) 1 (‖p‖⁻¹ • p) ≠ 0 := by
      simp [leftRightMulCLM_one_one, hL, hp]
    exact differentiableAt_framedAntiSelfDualFieldStrength_of_similarity hv hq hwt hp a α hM hΘ h0

end SimilarityOrbitCurves
end MonopoleEquations

namespace MonopoleEquations
namespace SimilarityOrbitCurves
variable {r s : ℕ}

theorem imaginaryUnits_re (b : Fin 3) : (imaginaryUnits b).re = 0 := by fin_cases b <;> simp [imaginaryUnits]

theorem exists_isSmoothCurve_rotation [Fact SimilarityPullbackCurves] [Fact EnergyDensityProperties] [Fact SimilarityPullbackLaws] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hc : v.IsCentred)
    (b : Fin 3) : ∃ η : ℝ, η ≠ 0 ∧ ∃ w, v.IsSmoothCurve w ∧
      HasDerivAt (fun t => (w t).centreAndScale) ((0 : RealFourSpace), (0 : ℝ)) 0 ∧
      ∀ p : RealFourSpace, p ≠ 0 → ∀ a, ∀ t : ℝ,
        (w t).framedAntiSelfDualFieldStrength p a = v.framedAntiSelfDualFieldStrength (leftRightMulCLM (NormedSpace.exp ((η * Real.sin t) • imaginaryUnits b)) 1 p) a := by
  obtain ⟨ε, hε, hsym⟩ := (Fact.out : SimilarityPullbackCurves) r s v hv
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  obtain ⟨κ, hκ, hκε⟩ := Metric.continuousAt_iff.1 (hexp.continuous.continuousAt (x := (0 : ℍ))) ε hε
  set K := ‖imaginaryUnits b‖ + 1 with hKdef
  have hK : 0 < K := by positivity
  set η := κ / (2 * K) with hηdef
  have hη : 0 < η := by positivity
  set q : ℝ → ℍ := fun t => NormedSpace.exp ((η * Real.sin t) • imaginaryUnits b) with hqdef
  have hq : ContDiff ℝ ∞ q :=
    hexp.comp ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
  have hq1 : ∀ t, ‖q t‖ = 1 := by
    intro t; simp [hqdef, Quaternion.norm_exp, imaginaryUnits_re]
  have hb : ∀ t : ℝ, ‖(fun _ : ℝ => (0 : RealFourSpace)) t‖ < ε ∧ ‖q t - 1‖ < ε := by
    intro t
    refine ⟨by simpa using hε, ?_⟩
    have hsm : ‖(η * Real.sin t) • imaginaryUnits b‖ < κ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
      have h1 := Real.abs_sin_le_one t
      have h2 : ‖imaginaryUnits b‖ ≤ K := by simp [hKdef]
      have h3 : η * K = κ / 2 := by rw [hηdef]; field_simp
      calc η * |Real.sin t| * ‖imaginaryUnits b‖ ≤ η * 1 * K := by gcongr
        _ = κ / 2 := by rw [mul_one, h3]
        _ < κ := by linarith
    have := hκε (x := (η * Real.sin t) • imaginaryUnits b) (by simpa [dist_eq_norm] using hsm)
    simpa [hqdef, dist_eq_norm, NormedSpace.exp_zero] using this
  obtain ⟨w, u, hw, hwt⟩ := hsym (fun _ => 0) q contDiff_const hq rfl (by simp [hqdef]) hb
  refine ⟨η, hη.ne', w, hw, ?_, ?_⟩
  · have hcen : (fun t => (w t).centreAndScale) = fun _ => ((0 : RealFourSpace), (0 : ℝ)) :=
      funext fun t => centreAndScale_of_rotation hv hc (hq1 t) (hwt t).1 (hwt t).2.1
    rw [hcen]
    exact (hasDerivAt_const (0 : ℝ) ((0 : RealFourSpace), (0 : ℝ))).congr_deriv rfl
  · intro p hp a t
    exact framedAntiSelfDualFieldStrength_eq_of_rotation hv (hq1 t) (hwt t).1 (hwt t).2.1 (hwt t).2.2 hp a

end SimilarityOrbitCurves
end MonopoleEquations
