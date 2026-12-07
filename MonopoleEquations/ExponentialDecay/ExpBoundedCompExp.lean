import MonopoleEquations.ExponentialDecay.DiskCutoff
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem isOpenSupersetOfLeftHalfPlane_leftHalfPlane {s₁ : ℝ} (hs : 0 < s₁) : IsOpenSupersetOfLeftHalfPlane (leftHalfPlane s₁) 0 :=
  ⟨isOpen_lt Complex.continuous_re continuous_const, fun w hw => show w.re < s₁ by linarith⟩

theorem smoothAndExpBounded_of_iteratedFDerivNorm_le {U : Set ℂ} {s₀ : ℝ} {f : ℂ → A} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j, ∃ M, ∀ w, iteratedFDerivNorm j f w ≤ M) : SmoothAndExpBounded U 0 s₀ f := by
  choose M hM using hb
  exact ⟨hf.contDiffOn, M, fun j w _ => by simpa using hM j w⟩

theorem smoothAndExpBounded_comp_exp_of_scaledDerivBound [Fact CylinderChartProperties] {U : Set ℂ} {f : ℂ → A} {a : ℝ} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hT : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) : SmoothAndExpBounded U a 0 (fun w => f (Complex.exp w)) :=
  ⟨(hf.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn
    (fun w _ => Set.mem_compl_singleton_iff.2 (Complex.exp_ne_zero w))).mono (subset_univ _),
    expBoundedOnLeftHalfPlane_comp_exp_of_scaledDerivBound hf hT⟩

theorem scaledDerivBoundNearOrigin_add {a : ℝ} {f g h : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hg : ContDiffOn ℝ ∞ g puncturedPlane)
    (h1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) (h2 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C g) (he : ∀ z, h z = f z + g z) :
    ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C h := fun j => by
  obtain ⟨C1, k1⟩ := h1 j
  obtain ⟨C2, k2⟩ := h2 j
  exact ⟨C1 + C2, PuncturedDiscDerivBound.congr_of_eventuallyEq (PuncturedDiscDerivBound.add hf hg k1 k2) fun z _ _ => Filter.Eventually.of_forall he⟩
end

theorem smoothAndExpBounded_cos_im {U : Set ℂ} {s₀ : ℝ} : SmoothAndExpBounded U 0 s₀ (fun w : ℂ => Real.cos w.im) := by
  have hf : ContDiff ℝ ∞ (fun w : ℂ => Real.cos w.im) := Real.contDiff_cos.comp Complex.imCLM.contDiff
  exact smoothAndExpBounded_of_iteratedFDerivNorm_le hf fun j => exists_iteratedFDerivNorm_le_of_im_periodic (p := 2 * Real.pi) (by positivity) hf
    (fun x => by simp [Real.cos_add_two_pi]) (fun x r => by simp) j

theorem smoothAndExpBounded_sin_im {U : Set ℂ} {s₀ : ℝ} : SmoothAndExpBounded U 0 s₀ (fun w : ℂ => Real.sin w.im) := by
  have hf : ContDiff ℝ ∞ (fun w : ℂ => Real.sin w.im) := Real.contDiff_sin.comp Complex.imCLM.contDiff
  exact smoothAndExpBounded_of_iteratedFDerivNorm_le hf fun j => exists_iteratedFDerivNorm_le_of_im_periodic (p := 2 * Real.pi) (by positivity) hf
    (fun x => by simp [Real.sin_add_two_pi]) (fun x r => by simp) j

theorem quaternionExpJ_eq (α : ℝ) : quaternionExpJ α = Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;> simp [quaternionMk]

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := funext quaternionExpJ_eq
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem smoothAndExpBounded_quaternionMul_expJ {U : Set ℂ} {s₀ : ℝ} : SmoothAndExpBounded U 0 s₀ (fun w : ℂ => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2))) := by
  have h1 : ContDiff ℝ ∞ (fun w : ℂ => -w.im / 2) := (Complex.imCLM.contDiff.neg).div_const 2
  have hf : ContDiff ℝ ∞ (fun w : ℂ => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2))) :=
    bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp (contDiff_quaternionExpJ.comp h1)
  refine smoothAndExpBounded_of_iteratedFDerivNorm_le hf fun j => exists_iteratedFDerivNorm_le_of_im_periodic (p := 4 * Real.pi) (by positivity) hf (fun x => ?_)
    (fun x r => by simp) j
  have e : -(x + ((4 * Real.pi : ℝ) : ℂ) * Complex.I).im / 2 = -x.im / 2 - 2 * Real.pi := by
    simp; ring
  rw [e]
  simp only [quaternionExpJ, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem smoothAndExpBounded_exp_logConformalFactor [h : Fact CylinderChartProperties] {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {U : Set ℂ} (hA : IsOpenSupersetOfLeftHalfPlane U 0) :
    SmoothAndExpBounded U (coneExponent τ) 0 (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) := by
  have hch := (h.out.1 τ hτ)
  have hs : ContDiffOn ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) U :=
    (Real.contDiff_exp.comp_contDiffOn hch.1.isSmoothPositiveOn_source.contDiffOn_logConformalFactor).mono (subset_univ _)
  refine SmoothAndExpBounded.of_expBoundedOnLeftHalfPlane_of_periodic (p := 2 * Real.pi) (s' := -2) hA (by positivity) hs (fun x => ?_) ?_
  · have e : Complex.exp (x + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp x := by
      rw [Complex.exp_add]; push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
    simp only [cylinderMetric, e]
    simp
  · obtain ⟨-, C, hC⟩ := SmoothAndExpBounded.exp_mul_re (U := univ) (s₀ := -2) (coneExponent τ)
    refine ⟨C, CylinderDerivBound.congr_of_eventuallyEq hC fun w hw => ?_⟩
    have hO : IsOpen {x : ℂ | x.re < -1} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hO.mem_nhds (show w.re < -1 by linarith)] with x hx
    rw [hch.2 x (le_of_lt hx)]
end CylinderExpBoundedPotentials
end MonopoleEquations
