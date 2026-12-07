import MonopoleEquations.ControlledCharts.TransitionMapNormBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

theorem isSmoothNear_add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : A → ℝ} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2
  exact h1.add h2

theorem isSmoothNear_const_mul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A → ℝ} {x : A} (a : ℝ)
    (hf : IsSmoothNear f x) : IsSmoothNear (fun y => a * f y) x := by
  filter_upwards [hf] with y h1
  exact contDiffAt_const.mul h1

theorem isSmoothNear_const {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (b : B) (x : A) : IsSmoothNear (fun _ : A => b) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

theorem isSmoothNear_logNorm {z : ℂ} (hz : z ≠ 0) : IsSmoothNear logNorm z := by
  filter_upwards [continuous_id.continuousAt.eventually_ne hz] with y hy
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)

theorem isSmoothNear_snd (x : ComplexTwoSpace) : IsSmoothNear (Prod.snd : ComplexTwoSpace → ℂ) x :=
  Filter.Eventually.of_forall fun _ => contDiff_snd.contDiffAt

theorem exists_depth_faceChart_eq_logNorm_add_smooth {c : ConstantChoice} (hL : TubeDepthPropertiesFor c) (hDB : DepthFunctionPropertiesFor c) (hC : CornerChartPropertiesFor c) (hs1 : 1 ≤ c.initialDepth) (D : TubeFace) {w0 : ℂ}
    (hw0 : w0 ≠ 0) (hw1 : w0 ≠ 1) (hM : IsSmoothNear (tubeCoordChangeFactor c.parameters D) (0, w0)) (hM1 : tubeCoordChangeFactor c.parameters D (0, w0) = 1)
    (Ψ : ComplexTwoSpace → ComplexTwoSpace) (S W : Set ComplexTwoSpace) (hR : ∀ q ∈ S, tubeCoordChange c.parameters D (Ψ q) = q)
    (hWp : ∀ p ∈ W, p.1 ≠ 0 → tubeChart c.parameters D p = faceChart D (tubeCoordChange c.parameters D p))
    (hΨ : IsSmoothNear Ψ (0, w0)) (hΨ0 : Ψ (0, w0) = (0, w0)) (E : TubeFace) :
    ∃ (a : ℝ) (G : ComplexTwoSpace → ℝ), IsSmoothNear G (0, w0) ∧ ∀ q ∈ S, q.1 ≠ 0 → Ψ q ∈ c.deepLocus D → Ψ q ∈ W →
      c.depth E (faceChart D q) = a * logNorm q.1 + G q := by
  have hsub : ∀ q ∈ S, q.1 ≠ 0 → Ψ q ∈ c.deepLocus D → Ψ q ∈ W →
      faceChart D q = tubeChart c.parameters D (Ψ q) ∧ logNorm q.1 = logNorm (Ψ q).1 + logNorm (tubeCoordChangeFactor c.parameters D (Ψ q)) := by
    intro q hq hq1 hD hW
    have hp1 : (Ψ q).1 ≠ 0 := hD.1
    have ht := hR q hq
    refine ⟨by rw [hWp _ hW hp1, ht], ?_⟩
    have e : q.1 = (Ψ q).1 * tubeCoordChangeFactor c.parameters D (Ψ q) := by
      conv_lhs => rw [← ht]
      rfl
    have hm : tubeCoordChangeFactor c.parameters D (Ψ q) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e
      exact hq1 e
    rw [e]
    exact logNorm_mul hp1 hm
  have hΨ2 : IsSmoothNear (fun q => (Ψ q).2) (0, w0) := isSmoothNear_comp (f := Ψ) (g := Prod.snd) hΨ (isSmoothNear_snd _)
  have hsmb : ∀ f : ℂ → ℝ, IsSmoothNear f w0 → IsSmoothNear (fun q => f (Ψ q).2) (0, w0) := by
    intro f hf
    refine isSmoothNear_comp (f := fun q => (Ψ q).2) (g := f) hΨ2 ?_
    show IsSmoothNear f (Ψ (0, w0)).2
    rw [hΨ0]
    exact hf
  have hdb := (properties_of_depthFunctionPropertiesFor hDB D).1 c.initialDepth hs1 w0 hw0 hw1
  by_cases hED : E = D
  · subst hED
    refine ⟨-faceMultiplicity E, fun q => faceMultiplicity E * (logNorm (tubeCoordChangeFactor c.parameters E (Ψ q)) + rampedDepthCorrection c.initialDepth E (Ψ q).2), ?_, ?_⟩
    · have h1 : IsSmoothNear (fun q => logNorm (tubeCoordChangeFactor c.parameters E (Ψ q))) (0, w0) := by
        refine isSmoothNear_comp (f := tubeCoordChangeFactor c.parameters E ∘ Ψ) (g := logNorm) (isSmoothNear_comp (f := Ψ) (g := tubeCoordChangeFactor c.parameters E) hΨ ?_) ?_
        · rw [hΨ0]
          exact hM
        · show IsSmoothNear logNorm (tubeCoordChangeFactor c.parameters E (Ψ (0, w0)))
          rw [hΨ0, hM1]
          exact isSmoothNear_logNorm one_ne_zero
      exact isSmoothNear_const_mul _ (isSmoothNear_add h1 (hsmb _ hdb.1))
    · intro q hq hq1 hD hW
      obtain ⟨e1, e2⟩ := hsub q hq hq1 hD hW
      rw [e1, ((hL E).2.1 _ hD).1]
      simp only [tubeLogWeight]
      rw [e2]
      ring
  · by_cases hEn : ∃ j, E = neighborFace D j
    · obtain ⟨j, rfl⟩ := hEn
      refine ⟨0, fun q => c.neighbourDepth D j (Ψ q).2, hsmb (c.neighbourDepth D j) (hdb.2 j), ?_⟩
      intro q hq hq1 hD hW
      obtain ⟨e1, -⟩ := hsub q hq hq1 hD hW
      rw [e1, ((hL D).2.1 _ hD).2.1 j]
      ring
    · push Not at hEn
      refine ⟨0, fun _ => 0, isSmoothNear_const _ _, ?_⟩
      intro q hq hq1 hD hW
      obtain ⟨e1, -⟩ := hsub q hq hq1 hD hW
      rw [e1, ((hL D).2.1 _ hD).2.2 E hED hEn]
      ring

end MonopoleEquations.DepthFunctionDomination
