import MonopoleEquations.ExponentialDecay.IteratedDerivOfDirectionalDerivs
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

theorem norm_le_of_derivAlongReal_le_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℂ → E) (S S' a B C₀ : ℝ)
    (hS : S < S') (ha : 0 < a) (hB : 0 ≤ B) (hA : ContDiffOn ℝ ∞ A (leftHalfPlane S'))
    (hdec : ∀ x : ℂ, x.re ≤ 0 → ‖A x‖ ≤ C₀ * Real.exp (1 / 10 * x.re))
    (hF : ∀ x : ℂ, x.re ≤ S → ‖derivAlongReal A x‖ ≤ B * Real.exp (a * x.re)) (w : ℂ) (hw : w.re ≤ S) :
    ‖A w‖ ≤ B / a * Real.exp (a * w.re) := by
  set φ : ℝ → E := fun s => A ((s : ℂ) + (w.im : ℂ) * Complex.I) with hφ
  have hre : ∀ s : ℝ, ((s : ℂ) + (w.im : ℂ) * Complex.I).re = s := fun s => by simp
  have hmem : ∀ s : ℝ, s ≤ w.re → ((s : ℂ) + (w.im : ℂ) * Complex.I) ∈ leftHalfPlane S' := fun s hs => by
    simp only [leftHalfPlane, Set.mem_setOf_eq, hre]
    linarith
  have hderiv : ∀ s : ℝ, s ≤ w.re → HasDerivAt φ (derivAlongReal A ((s : ℂ) + (w.im : ℂ) * Complex.I)) s := by
    intro s hs
    have hA' : DifferentiableAt ℝ A ((s : ℂ) + (w.im : ℂ) * Complex.I) :=
      (hA.contDiffAt ((isOpen_leftHalfPlane S').mem_nhds (hmem s hs))).differentiableAt (by simpa using nle 1)
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) + (w.im : ℂ) * Complex.I) 1 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((w.im : ℂ) * Complex.I)
    exact hA'.hasFDerivAt.comp_hasDerivAt s h1
  have hφw : φ w.re = A w := by simp [hφ, Complex.re_add_im]
  have key : ∀ s₀ : ℝ, s₀ ≤ min 0 w.re →
      ‖A w‖ - B / a * Real.exp (a * w.re) ≤ C₀ * Real.exp (1 / 10 * s₀) := by
    intro s₀ hs₀
    have hs₀w : s₀ ≤ w.re := hs₀.trans (min_le_right _ _)
    have hs₀0 : s₀ ≤ 0 := hs₀.trans (min_le_left _ _)
    have hBd : ∀ s, HasDerivAt
        (fun s => ‖φ s₀‖ + B / a * (Real.exp (a * s) - Real.exp (a * s₀)))
        (B * Real.exp (a * s)) s := by
      intro s
      have h := (Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id s).const_mul a)
      have h' := ((h.sub_const (Real.exp (a * s₀))).const_mul (B / a)).const_add ‖φ s₀‖
      have ha' := ha.ne'
      exact h'.congr_deriv (by field_simp)
    have hbound : ∀ s ∈ Set.Ico s₀ w.re,
        ‖derivAlongReal A ((s : ℂ) + (w.im : ℂ) * Complex.I)‖ ≤ B * Real.exp (a * s) := by
      intro s hs
      have := hF ((s : ℂ) + (w.im : ℂ) * Complex.I) (by rw [hre]; linarith [hs.2])
      rwa [hre] at this
    have bnd := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := s₀) (b := w.re)
      (f' := fun s => derivAlongReal A ((s : ℂ) + (w.im : ℂ) * Complex.I))
      (B := fun s => ‖φ s₀‖ + B / a * (Real.exp (a * s) - Real.exp (a * s₀)))
      (B' := fun s => B * Real.exp (a * s))
      (fun s hs => (hderiv s hs.2).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s hs.2.le).hasDerivWithinAt)
      (by simp) hBd hbound (x := w.re) ⟨hs₀w, le_rfl⟩
    rw [hφw] at bnd
    have h1 : ‖φ s₀‖ ≤ C₀ * Real.exp (1 / 10 * s₀) := by
      have := hdec ((s₀ : ℂ) + (w.im : ℂ) * Complex.I) (by rw [hre]; exact hs₀0)
      rwa [hre] at this
    have h2 : 0 ≤ B / a * Real.exp (a * s₀) := by positivity
    nlinarith
  have ht : Tendsto (fun s₀ : ℝ => C₀ * Real.exp (1 / 10 * s₀)) atBot (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 10))
    simpa using this.const_mul C₀
  have hev : ∀ᶠ s₀ in atBot, ‖A w‖ - B / a * Real.exp (a * w.re) ≤ C₀ * Real.exp (1 / 10 * s₀) :=
    (eventually_le_atBot (min 0 w.re)).mono fun s₀ hs₀ => key s₀ hs₀
  have := ge_of_tendsto ht hev
  linarith

theorem exists_iteratedFDerivNorm_le_of_derivAlongReal (S S' a₀ : ℝ) (hS0 : 0 ≤ S) (hS : S < S') (ha₀ : 0 < a₀) (i : ℕ) : ∃ c : ℝ,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℂ → E) (a B : ℝ) (C' : ℕ → ℝ),
    a₀ ≤ a → 0 ≤ B → ContDiffOn ℝ ∞ A (leftHalfPlane S') → ExpBoundedOnLeftHalfPlane (1 / 10) 0 C' A →
    (∀ k ≤ i, ∀ x : ℂ, x.re ≤ S → iteratedFDerivNorm k (derivAlongReal A) x ≤ B * Real.exp (a * x.re)) →
    ∀ x : ℂ, x.re ≤ S → iteratedFDerivNorm i A x ≤ c * B * Real.exp (a * x.re) := by
  induction i with
  | zero =>
    refine ⟨1 / a₀, fun E _ _ A a B C' ha hB hA hdec hF x hx => ?_⟩
    have h := norm_le_of_derivAlongReal_le_exp A S S' a B (C' 0) hS (by linarith) hB hA
      (fun y hy => by simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hdec 0 y hy)
      (fun y hy => by simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hF 0 le_rfl y hy) x hx
    rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
    refine h.trans ?_
    calc B / a * Real.exp (a * x.re) ≤ B / a₀ * Real.exp (a * x.re) := by gcongr
      _ = 1 / a₀ * B * Real.exp (a * x.re) := by ring
  | succ i ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨1 + c, fun E _ _ A a B C' ha hB hA hdec hF x hx => ?_⟩
    have hU := isOpen_leftHalfPlane S'
    have hxU : x ∈ leftHalfPlane S' := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
    have h3 := hc E (derivAlongImag A) a B (fun k => C' (k + 1)) ha hB (contDiffOn_derivAlongImag hU hA)
      (fun k y hy => by
        have hyU : y ∈ leftHalfPlane S' := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
        exact (iteratedFDerivNorm_derivAlongImag_le hU hA hyU k).trans (hdec (k + 1) y hy))
      (fun k hk y hy => by
        have hyU : y ∈ leftHalfPlane S' := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
        rw [iteratedFDerivNorm, iteratedFDeriv_congr_of_isOpen hU (fun z hz => derivAlongReal_derivAlongImag_comm hU hA hz) hyU k]
        exact (iteratedFDerivNorm_derivAlongImag_le hU (contDiffOn_derivAlongReal hU hA) hyU k).trans (hF (k + 1) (by omega) y hy))
      x hx
    calc iteratedFDerivNorm (i + 1) A x ≤ iteratedFDerivNorm i (derivAlongReal A) x + iteratedFDerivNorm i (derivAlongImag A) x := iteratedFDerivNorm_succ_le_add hU hA hxU i
      _ ≤ B * Real.exp (a * x.re) + c * B * Real.exp (a * x.re) :=
          add_le_add (hF i (by omega) x hx) h3
      _ = (1 + c) * B * Real.exp (a * x.re) := by ring

end UniformIteratedDerivBounds
end MonopoleEquations
