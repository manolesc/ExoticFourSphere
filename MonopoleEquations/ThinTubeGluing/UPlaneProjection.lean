import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds

def uPlaneProjection : RealFourSpace →L[ℝ] RealFourSpace :=
  (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
  (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

theorem uPlaneProjection_apply (x : RealFourSpace) (i : Fin 4) : uPlaneProjection x i = if i = 0 ∨ i = 2 then x i else 0 := by
  fin_cases i <;> simp [uPlaneProjection]

theorem uPlaneProjection_uPlaneProjection (x : RealFourSpace) : uPlaneProjection (uPlaneProjection x) = uPlaneProjection x := by
  ext i; rw [uPlaneProjection_apply, uPlaneProjection_apply]; split_ifs with h <;> simp_all

def uPlaneComplementProjection : RealFourSpace →L[ℝ] RealFourSpace := ContinuousLinearMap.id ℝ RealFourSpace - uPlaneProjection

theorem uPlaneComplementProjection_apply (x : RealFourSpace) : uPlaneComplementProjection x = x - uPlaneProjection x := rfl

theorem uPlaneProjection_uPlaneComplementProjection (x : RealFourSpace) : uPlaneProjection (uPlaneComplementProjection x) = 0 := by
  simp [uPlaneComplementProjection_apply, uPlaneProjection_uPlaneProjection]

def IsPartiallyStarShaped (U : Set RealFourSpace) : Prop := ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, x - uPlaneProjection x + t • uPlaneProjection x ∈ U

def basePointShift (w₀ x : RealFourSpace) : RealFourSpace := w₀ + (x - uPlaneProjection x)

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def precompCLM (π : RealFourSpace →L[ℝ] RealFourSpace) : (RealFourSpace →L[ℝ] W) →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace W).flip π

@[simp] theorem precompCLM_apply (π : RealFourSpace →L[ℝ] RealFourSpace) (φ : RealFourSpace →L[ℝ] W) : precompCLM π φ = φ.comp π := rfl

def flipCLM : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) :=
  (ContinuousLinearMap.flipₗᵢ ℝ RealFourSpace RealFourSpace W).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem flipCLM_apply (T : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) : flipCLM T = T.flip := rfl

theorem eq_precompCLM_add_precompCLM (φ : RealFourSpace →L[ℝ] W) : φ = precompCLM uPlaneProjection φ + precompCLM uPlaneComplementProjection φ := by
  ext h; simp [uPlaneComplementProjection_apply]

theorem uPlaneProjection_sub_add_smul (x : RealFourSpace) (t : ℝ) : uPlaneProjection (x - uPlaneProjection x + t • uPlaneProjection x) = t • uPlaneProjection x := by
  simp [map_add, map_sub, map_smul, uPlaneProjection_uPlaneProjection]

theorem norm_le_of_radialDeriv_add_smul_eq {U : Set RealFourSpace} {u G : RealFourSpace → W} {c C : ℝ} (hc : 1 ≤ c) (hU : IsOpen U)
    (hs : IsPartiallyStarShaped U) (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (uPlaneProjection x) + c • u x = G x)
    (hG : ∀ y ∈ U, ‖G y‖ ≤ C) : ∀ x ∈ U, ‖u x‖ ≤ C := by
  intro x hx
  set q := x - uPlaneProjection x with hq
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, q + t • uPlaneProjection x ∈ U := fun t ht => hs x hx t ht
  have hq0 : q ∈ U := by simpa using hγ 0 ⟨le_rfl, zero_le_one⟩
  have hc0 : c ≠ 0 := by linarith
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy =>
    ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hγd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • uPlaneProjection x) (uPlaneProjection x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (uPlaneProjection x)).const_add q
  set f : ℝ → W := fun t => t ^ c • u (q + t • uPlaneProjection x) with hf
  set f' : ℝ → W := fun t => t ^ (c - 1) • G (q + t • uPlaneProjection x) with hf'
  have hder : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hmem := hγ t ⟨ht.1.le, ht.2⟩
    have h1 : HasDerivAt (fun t : ℝ => t ^ c) (c * t ^ (c - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have h2 : HasDerivAt (fun t : ℝ => u (q + t • uPlaneProjection x))
        (fderiv ℝ u (q + t • uPlaneProjection x) (uPlaneProjection x)) t :=
      (hdiff _ hmem).hasFDerivAt.comp_hasDerivAt t (hγd t)
    have h3 := h1.smul h2
    have h4 := he _ hmem
    have h5 : uPlaneProjection (q + t • uPlaneProjection x) = t • uPlaneProjection x := by rw [hq]; exact uPlaneProjection_sub_add_smul x t
    rw [h5, map_smul] at h4
    have h6 : t ^ (c - 1) * t = t ^ c := by
      rw [Real.rpow_sub_one ht0]
      field_simp
    have h7 : f' t = t ^ c • fderiv ℝ u (q + t • uPlaneProjection x) (uPlaneProjection x) +
        (c * t ^ (c - 1)) • u (q + t • uPlaneProjection x) := by
      change t ^ (c - 1) • G (q + t • uPlaneProjection x) = _
      rw [← h4, smul_add, smul_smul, smul_smul, h6, mul_comm (t ^ (c - 1)) c]
    rw [h7]
    exact h3
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f' t‖ ≤ C := by
    intro t ht
    have h1 : t ^ (c - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
    have h0 : 0 ≤ t ^ (c - 1) := Real.rpow_nonneg ht.1.le _
    rw [hf', norm_smul, Real.norm_of_nonneg h0]
    calc t ^ (c - 1) * ‖G (q + t • uPlaneProjection x)‖ ≤ 1 * C :=
          mul_le_mul h1 (hG _ (hγ t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hC : 0 ≤ C := (norm_nonneg _).trans (hG x hx)
  have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖f 1 - f ε‖ ≤ C := by
    intro ε hε
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (a := ε) (b := 1)
      (C := C) (fun t ht => (hder t ⟨hε.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t ht => hbound t ⟨hε.1.trans_le ht.1, ht.2.le⟩) 1 ⟨hε.2.le, le_rfl⟩
    refine this.trans ?_
    nlinarith [hε.1, hε.2]
  have hcont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun t : ℝ => t ^ c) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have h2 : ContinuousAt (fun t : ℝ => u (q + t • uPlaneProjection x)) 0 := by
      have h3 : ContinuousAt u (q + (0 : ℝ) • uPlaneProjection x) := by
        simpa using (hdiff q hq0).continuousAt
      exact ContinuousAt.comp (f := fun t : ℝ => q + t • uPlaneProjection x) h3 (hγd 0).continuousAt
    exact h1.smul h2
  have hf0 : f 0 = 0 := by simp [hf, Real.zero_rpow hc0]
  have hf1 : f 1 = u x := by simp [hf, hq]
  have hlim : Tendsto (fun ε => ‖f 1 - f ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖f 1 - f 0‖) :=
    ((tendsto_const_nhds.sub hcont.tendsto).norm).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖f 1 - f ε‖ ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hmv ε hε
  have := le_of_tendsto hlim hev
  simpa [hf0, hf1] using this

theorem norm_sub_le_of_radialDeriv_eq {U : Set RealFourSpace} {f : RealFourSpace → W} {Gt : RealFourSpace → (RealFourSpace →L[ℝ] W)} {C : ℝ} (hU : IsOpen U)
    (hs : IsPartiallyStarShaped U) (hu : ContDiffOn ℝ ∞ f U)
    (he : ∀ x ∈ U, fderiv ℝ f x (uPlaneProjection x) = Gt x (uPlaneProjection x))
    (hG : ∀ y ∈ U, ‖Gt y‖ ≤ C) : ∀ x ∈ U, ‖f x - f (x - uPlaneProjection x)‖ ≤ C * ‖uPlaneProjection x‖ := by
  intro x hx
  set q := x - uPlaneProjection x with hq
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, q + t • uPlaneProjection x ∈ U := fun t ht => hs x hx t ht
  have hq0 : q ∈ U := by simpa using hγ 0 ⟨le_rfl, zero_le_one⟩
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hγd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • uPlaneProjection x) (uPlaneProjection x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (uPlaneProjection x)).const_add q
  set g : ℝ → W := fun t => f (q + t • uPlaneProjection x) with hg
  set g' : ℝ → W := fun t => Gt (q + t • uPlaneProjection x) (uPlaneProjection x) with hg'
  have hder : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hmem := hγ t ⟨ht.1.le, ht.2⟩
    have h2 : HasDerivAt g (fderiv ℝ f (q + t • uPlaneProjection x) (uPlaneProjection x)) t :=
      (hdiff _ hmem).hasFDerivAt.comp_hasDerivAt t (hγd t)
    have h4 := he _ hmem
    have h5 : uPlaneProjection (q + t • uPlaneProjection x) = t • uPlaneProjection x := by rw [hq]; exact uPlaneProjection_sub_add_smul x t
    rw [h5, map_smul, map_smul] at h4
    have h6 : fderiv ℝ f (q + t • uPlaneProjection x) (uPlaneProjection x) = g' t := smul_right_injective W ht0 h4
    rw [← h6]; exact h2
  have hC : 0 ≤ C := (norm_nonneg _).trans (hG x hx)
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g' t‖ ≤ C * ‖uPlaneProjection x‖ := fun t ht =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG _ (hγ t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _))
  have hK : 0 ≤ C * ‖uPlaneProjection x‖ := mul_nonneg hC (norm_nonneg _)
  have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖g 1 - g ε‖ ≤ C * ‖uPlaneProjection x‖ := by
    intro ε hε
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (a := ε) (b := 1)
      (C := C * ‖uPlaneProjection x‖) (fun t ht => (hder t ⟨hε.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt)
      (fun t ht => hbound t ⟨hε.1.trans_le ht.1, ht.2.le⟩) 1 ⟨hε.2.le, le_rfl⟩
    refine this.trans ?_
    nlinarith [hε.1, hε.2]
  have hcont : ContinuousAt g 0 := by
    have h3 : ContinuousAt f (q + (0 : ℝ) • uPlaneProjection x) := by
      simpa using (hdiff q hq0).continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => q + t • uPlaneProjection x) h3 (hγd 0).continuousAt
  have hf0 : g 0 = f q := by simp [hg]
  have hf1 : g 1 = f x := by simp [hg, hq]
  have hlim : Tendsto (fun ε => ‖g 1 - g ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖g 1 - g 0‖) :=
    ((tendsto_const_nhds.sub hcont.tendsto).norm).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖g 1 - g ε‖ ≤ C * ‖uPlaneProjection x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hmv ε hε
  have := le_of_tendsto hlim hev
  rwa [hf0, hf1] at this

end
end NormalFormSliceJets
end MonopoleEquations
