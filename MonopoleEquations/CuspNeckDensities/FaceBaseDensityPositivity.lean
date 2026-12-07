import MonopoleEquations.CuspNeckDensities.NeighbourDepthSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def faceBaseDensity (c : ConstantChoice) (D : TubeFace) (q : (ℝ × ℝ) × ℂ) : ℝ := c.basePotential q.1.1 D q.2 +
  (selfInteractionTerm c.lengthOffset q.1.2 (c.neighbourDepth D 2 q.2) + farInteractionTerm c.lengthOffset q.1.2 (c.neighbourDepth D 2 q.2) - selfInteractionTerm c.lengthOffset q.1.1 (c.neighbourDepth D 2 q.2) -
    farInteractionTerm c.lengthOffset q.1.1 (c.neighbourDepth D 2 q.2))
lemma faceBaseDensity_horizontalNeg (c : ConstantChoice) (t t' : ℝ) (w : ℂ) : faceBaseDensity c .horizontalNeg ((t, t'), w) = basePotentialNeck c t t' w := rfl
lemma faceBaseDensity_diag_eq_basePotential (c : ConstantChoice) (D : TubeFace) (t : ℝ) (w : ℂ) : faceBaseDensity c D ((t, t), w) = c.basePotential t D w := by
  simp only [faceBaseDensity]; ring

lemma traceSecondDeriv_eq_trace_iteratedFDeriv_two (u : ℂ → ℝ) (z : ℂ) : traceSecondDeriv u z = Laplacian.laplacian u z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]; rfl

section
variable [hP : Fact ProfileFunctionProperties]

lemma isSmoothNear_selfInteractionTerm_and_farInteractionTerm (c : ConstantChoice) (hA : 0 < c.lengthOffset) (hs : 0 ≤ c.initialDepth) (D : TubeFace) (hD : isVertical D = false) (j : Fin 3)
    (s : ℝ × ℝ → ℝ) (hs0 : ContDiff ℝ ∞ s) (h0 : s (0, 0) = 0) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    IsSmoothNear (fun q : (ℝ × ℝ) × ℂ => selfInteractionTerm c.lengthOffset (s q.1) (c.neighbourDepth D j q.2)) ((0, 0), w) ∧
    IsSmoothNear (fun q : (ℝ × ℝ) × ℂ => farInteractionTerm c.lengthOffset (s q.1) (c.neighbourDepth D j q.2)) ((0, 0), w) := by
  have hl : 0 ≤ c.neighbourDepth D j w := smoothRamp_nonneg hs
  have hj := hP.out.isSmoothNear_jointly c.lengthOffset hA (0, c.neighbourDepth D j w) (by simp; linarith) (by simp) (by simp)
  have hm : IsSmoothNear (fun q : (ℝ × ℝ) × ℂ => (s q.1, c.neighbourDepth D j q.2)) ((0, 0), w) :=
    isSmoothNear_prodMk (isSmoothNear_comp (isSmoothNear_of_contDiff hs0 _) (isSmoothNear_of_contDiff contDiff_fst _)) (isSmoothNear_comp_snd (isSmoothNear_neighbourDepth c D hD hs j hw0 hw1))
  refine ⟨isSmoothNear_comp (f := fun q : (ℝ × ℝ) × ℂ => (s q.1, c.neighbourDepth D j q.2)) (g := fun z : ℝ × ℝ => selfInteractionTerm c.lengthOffset z.1 z.2) ?_ hm,
    isSmoothNear_comp (f := fun q : (ℝ × ℝ) × ℂ => (s q.1, c.neighbourDepth D j q.2)) (g := fun z : ℝ × ℝ => farInteractionTerm c.lengthOffset z.1 z.2) ?_ hm⟩
  · simpa [h0] using hj.1
  · simpa [h0] using hj.2

lemma isSmoothNear_faceBaseDensity (c : ConstantChoice) (hA : 0 < c.lengthOffset) (hs : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) (D : TubeFace) (hD : isVertical D = false)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : IsSmoothNear (faceBaseDensity c D) ((0, 0), w) := by
  have g1 := fun j => isSmoothNear_selfInteractionTerm_and_farInteractionTerm c hA hs D hD j (fun x => x.1) contDiff_fst rfl hw0 hw1
  have g2 := fun j => isSmoothNear_selfInteractionTerm_and_farInteractionTerm c hA hs D hD j (fun x => x.2) contDiff_snd rfl hw0 hw1
  have hB : IsSmoothNear (fun q : (ℝ × ℝ) × ℂ => c.basePotential q.1.1 D q.2) ((0, 0), w) := by
    unfold ConstantChoice.basePotential
    refine isSmoothNear_add (isSmoothNear_comp_snd (isSmoothNear_pantsLogDensity hw0 hw1)) (isSmoothNear_sum fun j => ?_)
    refine isSmoothNear_add (isSmoothNear_add (isSmoothNear_neg (isSmoothNear_comp_snd (g := fun y => smoothStep (c.neighbourDepth D j y - c.terminalDepth) * pantsEndLogDensity D j y)
      (isSmoothNear_smoothStep_mul_pantsEndLogDensity c D hD hs hs3 j hw0 hw1))) (g1 j).1) ?_
    cases cornerInTriangle D j
    · simpa using (g1 j).2
    · simpa using isSmoothNear_const (0 : ℝ) (((0 : ℝ), (0 : ℝ)), w)
  exact isSmoothNear_add hB (isSmoothNear_sub (isSmoothNear_sub (isSmoothNear_add (g2 2).1 (g2 2).2) (g1 2).1) (g1 2).2)

def annulusAwayFromOne (c : ConstantChoice) (δ : ℝ) : Set ℂ := {w | Real.exp (-c.terminalDepth) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp c.terminalDepth ∧ δ ≤ ‖w - 1‖}
lemma isCompact_annulusAwayFromOne (c : ConstantChoice) (δ : ℝ) : IsCompact (annulusAwayFromOne c δ) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun w : ℂ => ‖w - 1‖)))
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp c.terminalDepth)).subset ?_
    intro w hw; simpa using hw.2.1
lemma ne_zero_and_ne_one_of_mem_annulusAwayFromOne {c : ConstantChoice} {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : w ∈ annulusAwayFromOne c δ) : w ≠ 0 ∧ w ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro rfl; have := hw.1; simp at this; linarith [Real.exp_pos (-c.terminalDepth)]
  · rintro rfl; have := hw.2.2; simp at this; linarith

variable [hL : Fact TraceSecondDerivRules]

lemma exists_traceSecondDeriv_faceBaseDensity_pos (c : ConstantChoice) (hA : 0 < c.lengthOffset) (hs : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) (D : TubeFace) (hD : isVertical D = false)
    (hpos : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => c.basePotential 0 D w) w)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t0 > 0, ∀ s s' : ℝ, 0 ≤ s → s ≤ t0 → 0 ≤ s' → s' ≤ t0 → ∀ w ∈ annulusAwayFromOne c δ,
      IsSmoothNear (fun y => faceBaseDensity c D ((s, s'), y)) w ∧ 0 < traceSecondDeriv (fun y => faceBaseDensity c D ((s, s'), y)) w := by
  have key : ∀ y ∈ annulusAwayFromOne c δ, ∀ᶠ z : (ℝ × ℝ) × ℂ in 𝓝 (((0 : ℝ), (0 : ℝ)), y),
      IsSmoothNear (fun y' => faceBaseDensity c D (z.1, y')) z.2 ∧ 0 < traceSecondDeriv (fun y' => faceBaseDensity c D (z.1, y')) z.2 := by
    intro y hy
    obtain ⟨h0, h1⟩ := ne_zero_and_ne_one_of_mem_annulusAwayFromOne hδ hy
    have hsm := isSmoothNear_faceBaseDensity c hA hs hs3 D hD h0 h1
    have hc := hL.out.isSmoothNear_traceSecondDeriv hsm
    have hv : 0 < traceSecondDeriv (fun y' => faceBaseDensity c D (((0 : ℝ), (0 : ℝ)), y')) y := by
      have : (fun y' => faceBaseDensity c D (((0 : ℝ), (0 : ℝ)), y')) = fun w : ℂ => c.basePotential 0 D w := by
        funext y'; exact faceBaseDensity_diag_eq_basePotential c D 0 y'
      rw [this, traceSecondDeriv_eq_trace_iteratedFDeriv_two]; exact hpos y h0 h1
    have hev := (contDiffAt_of_isSmoothNear hc).continuousAt.eventually (lt_mem_nhds hv)
    filter_upwards [eventually_isSmoothNear hsm, hev] with z hz1 hz2
    refine ⟨?_, hz2⟩
    exact isSmoothNear_comp (f := fun y' : ℂ => (z.1, y')) (g := faceBaseDensity c D) hz1 (isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) _)
  have := (isCompact_annulusAwayFromOne c δ).eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), (0 : ℝ)))
    (P := fun x y => IsSmoothNear (fun y' => faceBaseDensity c D (x, y')) y ∧ 0 < traceSecondDeriv (fun y' => faceBaseDensity c D (x, y')) y) key
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨ε / 2, by linarith, fun s s' hs0 hs1 hs'0 hs'1 w hw => hball ?_ w hw⟩
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hs0, abs_of_nonneg hs'0]
  exact max_lt (by linarith) (by linarith)
end

end MonopoleEquations.InitialDensityTraceSecondDeriv
