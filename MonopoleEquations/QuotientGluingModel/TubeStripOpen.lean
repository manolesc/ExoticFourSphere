import MonopoleEquations.QuotientGluingModel.LogNormPunctureBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripOpenness
open MonopoleEquations.BubbleGluing

def ContinuousOrPoleAwayFromZeroOne (E : ℂ → ℝ) : Prop := ∀ f0 : ℂ, f0 ≠ 0 → f0 ≠ 1 →
  ContinuousAt E f0 ∨ ∀ B : ℝ, ∀ᶠ f in 𝓝 f0, E f = E f0 ∨ B < E f

theorem ContinuousOrPoleAwayFromZeroOne.add_const {E : ℂ → ℝ} (h : ContinuousOrPoleAwayFromZeroOne E) (c : ℝ) : ContinuousOrPoleAwayFromZeroOne (fun f => E f + c) := by
  intro f0 h0 h1
  rcases h f0 h0 h1 with h | h
  · exact Or.inl (h.add continuousAt_const)
  · refine Or.inr fun B => (h (B - c)).mono fun f hf => ?_
    rcases hf with hf | hf
    · exact Or.inl (by simp only [hf])
    · exact Or.inr (by linarith)

theorem continuousOrPoleAwayFromZeroOne_scaledLogNorm (g : GluingData) : ContinuousOrPoleAwayFromZeroOne (fun f => g.scaledLogNorm f) := fun _ h0 _ =>
  Or.inl (continuousAt_scaledLogNorm g continuousAt_id h0)

theorem continuousOrPoleAwayFromZeroOne_const_sub_scaledLogNorm (g : GluingData) (c : ℝ) : ContinuousOrPoleAwayFromZeroOne (fun f => c - g.scaledLogNorm f) := fun _ h0 _ =>
  Or.inl (continuousAt_const.sub (continuousAt_scaledLogNorm g continuousAt_id h0))

theorem eventually_lt_norm_div_of_eq_zero {num den : ℂ → ℂ} {f0 : ℂ} (hn : ContinuousAt num f0) (hd : ContinuousAt den f0)
    (h0 : den f0 = 0) (hn0 : num f0 ≠ 0) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ f in 𝓝 f0, den f ≠ 0 → M < ‖num f / den f‖ := by
  set a := ‖num f0‖ / 2 with ha
  have a0 : 0 < a := by have := norm_pos_iff.2 hn0; rw [ha]; linarith
  have e1 : ∀ᶠ f in 𝓝 f0, a < ‖num f‖ :=
    hn.norm.eventually (lt_mem_nhds (by rw [ha]; linarith [norm_pos_iff.2 hn0]))
  have e2 : ∀ᶠ f in 𝓝 f0, ‖den f‖ < a / M :=
    hd.norm.eventually (gt_mem_nhds (by simp only [h0, norm_zero]; exact div_pos a0 hM))
  filter_upwards [e1, e2] with f h1 h2 h3
  rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 h3)]
  have : M * ‖den f‖ < M * (a / M) := mul_lt_mul_of_pos_left h2 hM
  rw [mul_div_cancel₀ _ hM.ne'] at this
  linarith

theorem continuousOrPoleAwayFromZeroOne_scaledLogNorm_div (g : GluingData) (hr : 0 < g.heightUnit) (num den : ℂ → ℂ) (hn : Continuous num)
    (hd : Continuous den) (hnz : ∀ f, f ≠ 0 → f ≠ 1 → num f ≠ 0) :
    ContinuousOrPoleAwayFromZeroOne (fun f => g.scaledLogNorm (num f / den f)) := by
  intro f0 h0 h1
  by_cases e : den f0 = 0
  · right
    intro B
    have hb := eventually_lt_norm_div_of_eq_zero hn.continuousAt hd.continuousAt e (hnz f0 h0 h1) _ (Real.exp_pos (B * g.heightUnit))
    filter_upwards [hb] with f hf
    by_cases e' : den f = 0
    · left; simp [e, e']
    · right
      have h2 := hf e'
      show B < g.scaledLogNorm (num f / den f)
      have hp : 0 < ‖num f / den f‖ := lt_trans (Real.exp_pos _) h2
      have h3 : B * g.heightUnit < logNorm (num f / den f) := by
        unfold logNorm; rw [Real.lt_log_iff_exp_lt hp]; exact h2
      unfold GluingData.scaledLogNorm; rw [lt_div_iff₀ hr]; exact h3
  · left
    exact continuousAt_scaledLogNorm g (hn.continuousAt.div hd.continuousAt e) (div_ne_zero (hnz f0 h0 h1) e)

theorem continuousOrPoleAwayFromZeroOne_neighborOffset (g : GluingData) (hr : 0 < g.heightUnit) (D : TubeFace) (j : Fin 3) : ContinuousOrPoleAwayFromZeroOne (g.neighborOffset D j) := by
  have g0 : ContinuousOrPoleAwayFromZeroOne (fun f => g.scaledLogNorm (transitionAtZero f)) := continuousOrPoleAwayFromZeroOne_scaledLogNorm_div g hr (fun f => 2 * f) (fun f => 2 - f)
    (by fun_prop) (by fun_prop) (fun f h0 _ => mul_ne_zero two_ne_zero h0)
  have gi : ContinuousOrPoleAwayFromZeroOne (fun f => g.scaledLogNorm (transitionAtInfinity f)) := continuousOrPoleAwayFromZeroOne_scaledLogNorm_div g hr (fun _ => 2) (fun f => 2 * f - 1)
    (by fun_prop) (by fun_prop) (fun _ _ _ => two_ne_zero)
  have gX : ContinuousOrPoleAwayFromZeroOne (fun f => g.scaledLogNorm (localCoordAtOne f)) := continuousOrPoleAwayFromZeroOne_scaledLogNorm_div g hr (fun f => 2 * (f - 1)) (fun f => f + 1)
    (by fun_prop) (by fun_prop) (fun f _ h1 => mul_ne_zero two_ne_zero (sub_ne_zero.2 h1))
  have gw := continuousOrPoleAwayFromZeroOne_scaledLogNorm g
  cases D <;> fin_cases j <;> (show ContinuousOrPoleAwayFromZeroOne (fun f => g.neighborOffset _ _ f); simp only [GluingData.neighborOffset]) <;> simp <;>
    first
    | with_reducible exact g0.add_const _ | with_reducible exact gi.add_const _
    | with_reducible exact gX.add_const _ | with_reducible exact gw.add_const _
    | with_reducible exact continuousOrPoleAwayFromZeroOne_const_sub_scaledLogNorm g _

theorem neg_one_lt_neighborLogRadius (D : TubeFace) (j : Fin 3) (ρ e : ℝ) (h : 200 * (|ρ| + 1) < e) :
    -1 < neighborLogRadius D j ρ e := by
  have := abs_nonneg ρ; have := le_abs_self ρ; have := neg_abs_le ρ
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

theorem lt_norm_logCellCoords (D : TubeFace) (j : Fin 3) (ρ e : ℝ) (h : 200 * (|ρ| + 1) < e) :
    30 < ‖logCellCoords D j ρ e‖ := by
  have := abs_nonneg ρ; have := le_abs_self ρ; have := neg_abs_le ρ
  refine lt_of_lt_of_le ?_ (norm_fst_le _)
  cases D <;> fin_cases j <;> simp [logCellCoords] <;>
    first
    | exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    | exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    | norm_num

theorem continuous_neighborLogRadius (D : TubeFace) (j : Fin 3) : Continuous fun x : ℝ × ℝ => neighborLogRadius D j x.1 x.2 := by
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> fun_prop

theorem continuous_logCellCoords (D : TubeFace) (j : Fin 3) : Continuous fun x : ℝ × ℝ => logCellCoords D j x.1 x.2 := by
  cases D <;> fin_cases j <;> simp [logCellCoords] <;> refine ⟨?_, ?_⟩ <;> fun_prop

theorem isOpen_setOf_scaledLogNorm_of_isOpen (g : GluingData) (hr : 0 < g.heightUnit) (P : ℝ → ℝ → Prop) (hP : IsOpen {x : ℝ × ℝ | P x.1 x.2})
    (hbig : ∀ ρ e, 200 * (|ρ| + 1) < e → P ρ e) (E : ℂ → ℝ) (hE : ContinuousOrPoleAwayFromZeroOne E) :
    IsOpen {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ P (g.scaledLogNorm p.1) (E p.2)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2, h3, hp⟩
  have cl : ContinuousAt (fun q : ComplexTwoSpace => g.scaledLogNorm q.1) p := continuousAt_scaledLogNorm g continuousAt_fst h1
  have O : IsOpen {q : ComplexTwoSpace | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have e0 : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 := O.mem_nhds ⟨h1, h2, h3⟩
  rcases hE p.2 h2 h3 with c | c
  · have c2 : ContinuousAt (fun q : ComplexTwoSpace => (g.scaledLogNorm q.1, E q.2)) p := cl.prodMk (c.comp continuousAt_snd)
    have e1 : ∀ᶠ q in 𝓝 p, P (g.scaledLogNorm q.1) (E q.2) := c2.eventually (hP.mem_nhds hp)
    filter_upwards [e0, e1] with q a b
    exact ⟨a.1, a.2.1, a.2.2, b⟩
  · have o1 : IsOpen {ρ : ℝ | P ρ (E p.2)} :=
      hP.preimage (continuous_id.prodMk continuous_const)
    have e1 : ∀ᶠ q in 𝓝 p, P (g.scaledLogNorm q.1) (E p.2) := cl.eventually (o1.mem_nhds hp)
    have e2 : ∀ᶠ q in 𝓝 p, |g.scaledLogNorm q.1| < |g.scaledLogNorm p.1| + 1 :=
      cl.abs.eventually (gt_mem_nhds (lt_add_one _))
    have e3 : ∀ᶠ q in 𝓝 p, E q.2 = E p.2 ∨ 200 * (|g.scaledLogNorm p.1| + 2) < E q.2 :=
      continuousAt_snd.tendsto.eventually (c _)
    filter_upwards [e0, e1, e2, e3] with q a b d f
    refine ⟨a.1, a.2.1, a.2.2, ?_⟩
    rcases f with f | f
    · rw [f]; exact b
    · exact hbig _ _ (by linarith)

theorem isOpen_tubeStrip (g : GluingData) (hr : 0 < g.heightUnit) (D : TubeFace) (m : ℝ) : IsOpen (g.tubeStrip D m) := by
  have S : ∀ j, IsOpen {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧
      (fun ρ e => -1 < neighborLogRadius D j ρ e ∧ 30 < ‖logCellCoords D j ρ e‖) (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)} := by
    intro j
    have hP : IsOpen {x : ℝ × ℝ | -1 < neighborLogRadius D j x.1 x.2 ∧ 30 < ‖logCellCoords D j x.1 x.2‖} :=
      (isOpen_lt continuous_const (continuous_neighborLogRadius D j)).inter
        (isOpen_lt continuous_const (continuous_logCellCoords D j).norm)
    exact isOpen_setOf_scaledLogNorm_of_isOpen g hr (fun ρ e => -1 < neighborLogRadius D j ρ e ∧ 30 < ‖logCellCoords D j ρ e‖) hP
      (fun ρ e h => ⟨neg_one_lt_neighborLogRadius D j ρ e h, lt_norm_logCellCoords D j ρ e h⟩) _ (continuousOrPoleAwayFromZeroOne_neighborOffset g hr D j)
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  have cl : ContinuousAt (fun q : ComplexTwoSpace => g.scaledLogNorm q.1) p := continuousAt_scaledLogNorm g continuousAt_fst h1
  have e4 : ∀ᶠ q : ComplexTwoSpace in 𝓝 p, -1 < g.scaledLogNorm q.1 := cl.eventually (lt_mem_nhds h4)
  have e5 : ∀ᶠ q : ComplexTwoSpace in 𝓝 p, g.scaledLogNorm q.1 < m := cl.eventually (gt_mem_nhds h5)
  have e6 : ∀ᶠ q in 𝓝 p, ∀ j, q ∈ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧
      (fun ρ e => -1 < neighborLogRadius D j ρ e ∧ 30 < ‖logCellCoords D j ρ e‖) (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)} :=
    eventually_all.2 fun j => (S j).mem_nhds ⟨h1, h2, h3, h6 j⟩
  filter_upwards [e4, e5, e6] with q a b c
  exact ⟨(c 0).1, (c 0).2.1, (c 0).2.2.1, a, b, fun j => (c j).2.2.2⟩

end MonopoleEquations.TubeStripOpenness
