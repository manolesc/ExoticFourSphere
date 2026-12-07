import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDecayBounds
open PlanarFieldEquations

theorem fderiv_iteratedFDeriv_one_eq_iteratedFDeriv_derivAlongReal (j : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (U : Set ℂ),
    IsOpen U → ContDiffOn ℝ ∞ f U → ∀ x ∈ U,
    fderiv ℝ (iteratedFDeriv ℝ j f) x 1 = iteratedFDeriv ℝ j (derivAlongReal f) x := by
  induction j with
  | zero =>
    intro A _ _ f U hU hf x hx
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
    rfl
  | succ j ih =>
    intro A _ _ f U hU hf x hx
    have e1 : ∀ g : ℂ → A, iteratedFDeriv ℝ (j + 1) g =
        (continuousMultilinearCurryRightEquiv' ℝ j ℂ A).symm ∘
          iteratedFDeriv ℝ j (fun y => fderiv ℝ g y) := by
      intro g; funext y; exact iteratedFDeriv_succ_eq_comp_right
    rw [e1, e1, LinearIsometryEquiv.comp_fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    refine congrArg _ ?_
    have hf' : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
    rw [ih (fun y => fderiv ℝ f y) U hU hf' x hx]
    apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hU.mem_nhds hy)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y) y :=
      (hf'.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hsym := hfy.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    ext v
    show fderiv ℝ (fun y => fderiv ℝ f y) y 1 v = fderiv ℝ (fun z => fderiv ℝ f z 1) y v
    rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp [hsym 1 v]

theorem iteratedFDerivNorm_le_of_derivAlongReal_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (s₁ ε a C D : ℝ) (j : ℕ) (f : ℂ → A)
    (hε : 0 < ε) (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f {w : ℂ | w.re < s₁})
    (hC : ∀ w : ℂ, w.re < s₁ → iteratedFDerivNorm j f w ≤ C * Real.exp (ε * w.re))
    (hD : ∀ w : ℂ, w.re < s₁ → iteratedFDerivNorm j (derivAlongReal f) w ≤ D * Real.exp (a * w.re)) :
    ∀ w : ℂ, w.re < s₁ → iteratedFDerivNorm j f w ≤ D / a * Real.exp (a * w.re) := by
  intro w hw
  have hU : IsOpen {w : ℂ | w.re < s₁} := isOpen_lt Complex.continuous_re continuous_const
  have hD0 : 0 ≤ D := by
    have h1 := hD w hw
    have h2 : 0 ≤ iteratedFDerivNorm j (derivAlongReal f) w := norm_nonneg _
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h (Real.exp_pos (a * w.re))
    linarith
  set φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) A :=
    fun t => iteratedFDeriv ℝ j f (w + (t : ℂ)) with hφ
  have hmem : ∀ t : ℝ, t ≤ 0 → (w + (t : ℂ)).re < s₁ := by
    intro t ht; simp; linarith
  have hderiv : ∀ t : ℝ, t ≤ 0 → HasDerivAt φ (iteratedFDeriv ℝ j (derivAlongReal f) (w + (t : ℂ))) t := by
    intro t ht
    have hx := hmem t ht
    have hca : ContDiffAt ℝ ∞ f (w + t) := hf.contDiffAt (hU.mem_nhds hx)
    have hdi : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (w + t) :=
      hca.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
    have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_add w
    have h2 := hdi.hasFDerivAt.comp_hasDerivAt t h1
    rw [← fderiv_iteratedFDeriv_one_eq_iteratedFDeriv_derivAlongReal j f _ hU hf _ hx]
    exact h2
  have key : ∀ T : ℝ, 0 < T →
      iteratedFDerivNorm j f w ≤ D / a * Real.exp (a * w.re) + C * Real.exp (ε * (w.re - T)) := by
    intro T hT
    have hB : ∀ t, HasDerivAt (fun t => D / a * Real.exp (a * (w.re + t)) + C * Real.exp (ε * (w.re - T)))
        (D * Real.exp (a * (w.re + t))) t := by
      intro t
      have h0 : HasDerivAt (fun t => a * (w.re + t)) a t := by
        simpa using ((hasDerivAt_id t).const_add w.re).const_mul a
      have := ((h0.exp).const_mul (D / a)).add_const (C * Real.exp (ε * (w.re - T)))
      refine this.congr_deriv ?_
      rw [mul_comm (Real.exp _) a, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := -T) (b := 0) (f := φ)
      (f' := fun t => iteratedFDeriv ℝ j (derivAlongReal f) (w + (t : ℂ))) ?_ ?_ ?_ hB ?_ (x := 0)
      ⟨by linarith, le_rfl⟩
    · simpa [φ] using this
    · intro t ht; exact (hderiv t ht.2).continuousAt.continuousWithinAt
    · intro t ht; exact (hderiv t ht.2.le).hasDerivWithinAt
    · have h1 := hC (w + ((-T : ℝ) : ℂ)) (hmem _ (by linarith))
      have h2 : (w + ((-T : ℝ) : ℂ)).re = w.re - T := by simp; ring
      rw [h2] at h1
      have h3 : 0 ≤ D / a * Real.exp (a * (w.re + -T)) := by positivity
      simp only [φ]
      linarith
    · intro t ht
      have h1 := hD _ (hmem t ht.2.le)
      have h2 : (w + (t : ℂ)).re = w.re + t := by simp
      rw [h2] at h1
      exact h1
  have ht : Tendsto (fun T : ℝ => D / a * Real.exp (a * w.re) + C * Real.exp (ε * (w.re - T))) atTop
      (𝓝 (D / a * Real.exp (a * w.re) + C * 0)) := by
    apply tendsto_const_nhds.add (tendsto_const_nhds.mul _)
    apply Real.tendsto_exp_atBot.comp
    rw [Filter.tendsto_atTop_atBot]
    intro b
    refine ⟨w.re - b / ε, fun T hT => ?_⟩
    have : ε * (w.re - T) ≤ ε * (b / ε) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have := ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun T hT => key T (by linarith)⟩)
  simpa using this

end HalfCylinderDecayBounds
end MonopoleEquations
