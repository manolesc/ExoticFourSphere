import MonopoleEquations.NeckSplicingLimits.CovariantDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearJetEstimates

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem sumCovariantDerivSq_eq_of_firstOrderOperator_eq (hcommId : CovariantDerivCommutatorIdentities) (γ : Fin 4 → W →L[ℝ] W') (γs : Fin 4 → W' →L[ℝ] W)
    (hγs : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0)
    (e : Frame) (U O : Set RealFourSpace) (b : RealFourSpace → W →L[ℝ] W') (h : RealFourSpace → W') (u : RealFourSpace → W)
    (he : e.IsSmoothOn U) (hUO : U ⊆ O) (hO : IsOpen O)
    (hb : ContDiffOn ℝ ∞ b O) (hh : ContDiffOn ℝ ∞ h O) (hu : ContDiffOn ℝ ∞ u U)
    (heq : ∀ x ∈ U, firstOrderOperatorWithPotential e γ b u x = h x) (x : RealFourSpace) (hx : x ∈ U) :
    sumCovariantDerivSq e (0 : Connection W) u x =
      ∑ j, γs j (e.directionalDeriv j h x - fderiv ℝ b x (e.basisVector j x) (u x) - b x (e.directionalDeriv j u x)) +
        (1 / 2 : ℝ) • ∑ j, ∑ i, γs i (γ j (∑ k, e.structureCoeff j i k x • e.directionalDeriv k u x)) := by
  have hU : IsOpen U := he.isOpen
  have hcomm' := hcommId W e U 0 u he contDiffOn_const hu
  have hdiff : ∀ i, DifferentiableAt ℝ (e.directionalDeriv i u) x := by
    intro i
    have := hcomm'.1 [i]
    simp only [iteratedCovariantDerivAlong, covariantDerivAlong_zero] at this
    exact (this.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hcomm : ∀ j i, e.directionalDeriv j (e.directionalDeriv i u) x = e.directionalDeriv i (e.directionalDeriv j u) x + ∑ k, e.structureCoeff j i k x • e.directionalDeriv k u x := by
    intro j i
    have := hcomm'.2.1 x hx j i
    simp only [covariantDerivAlong_zero, curvature_zero, zero_apply, zero_add] at this
    rw [← this]; abel
  have hdu : DifferentiableAt ℝ u x := (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hdh : DifferentiableAt ℝ h x :=
    (hh.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hUO hx))
  have hdb : DifferentiableAt ℝ b x :=
    (hb.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hUO hx))
  have hrow : ∀ j, ∑ i, γ i (e.directionalDeriv j (e.directionalDeriv i u) x) =
      e.directionalDeriv j h x - fderiv ℝ b x (e.basisVector j x) (u x) - b x (e.directionalDeriv j u x) := by
    intro j
    have hev : (fun y => ∑ i, γ i (e.directionalDeriv i u y)) =ᶠ[𝓝 x] fun y => h y - b y (u y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have := heq y hy
      simp only [firstOrderOperatorWithPotential] at this
      rw [← this]; abel
    have hF : HasFDerivAt (fun y => ∑ i, γ i (e.directionalDeriv i u y))
        (∑ i, (γ i).comp (fderiv ℝ (e.directionalDeriv i u) x)) x :=
      HasFDerivAt.fun_sum fun i _ => (γ i).hasFDerivAt.comp x (hdiff i).hasFDerivAt
    have e1 : e.directionalDeriv j (fun y => ∑ i, γ i (e.directionalDeriv i u y)) x = ∑ i, γ i (e.directionalDeriv j (e.directionalDeriv i u) x) := by
      show fderiv ℝ _ x (e.basisVector j x) = _
      rw [hF.fderiv]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]
      rfl
    have e2 : e.directionalDeriv j (fun y => h y - b y (u y)) x =
        e.directionalDeriv j h x - fderiv ℝ b x (e.basisVector j x) (u x) - b x (e.directionalDeriv j u x) := by
      show fderiv ℝ _ x (e.basisVector j x) = _
      rw [fderiv_fun_sub hdh (hdb.clm_apply hdu), fderiv_clm_apply hdb hdu]
      simp only [sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      simp only [Frame.directionalDeriv]
      abel
    rw [← e1, ← e2]
    show fderiv ℝ _ x (e.basisVector j x) = fderiv ℝ _ x (e.basisVector j x)
    rw [hev.fderiv_eq]
  have hc := sum_diag_eq_sum_comp_add_half_sum (fun i => (γ i).toLinearMap) (fun i => (γs i).toLinearMap)
    (by simpa using hγs) (fun j i => e.directionalDeriv j (e.directionalDeriv i u) x) (fun j i => ∑ k, e.structureCoeff j i k x • e.directionalDeriv k u x)
    hcomm
  simp only [ContinuousLinearMap.coe_coe] at hc
  have hl : sumCovariantDerivSq e (0 : Connection W) u x = ∑ j, e.directionalDeriv j (e.directionalDeriv j u) x := by
    simp [sumCovariantDerivSq, covariantDerivAlong_zero]
  rw [hl, hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hrow j, map_sum]

theorem norm_sumCovariantDerivSq_rhs_le (γ : Fin 4 → W →L[ℝ] W') (γs : Fin 4 → W' →L[ℝ] W) (G M s : ℝ) (a : W)
    (dh : Fin 4 → W') (db : Fin 4 → W →L[ℝ] W') (bx : W →L[ℝ] W') (du : Fin 4 → W)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (hG : 1 ≤ G) (hM : 1 ≤ M) (hs : 0 ≤ s)
    (hγ : ∀ i, ‖γ i‖ ≤ G) (hγs : ∀ i, ‖γs i‖ ≤ G) (hdh : ∀ j, ‖dh j‖ ≤ M * M)
    (hdb : ∀ j, ‖db j‖ ≤ M * M) (hbx : ‖bx‖ ≤ M) (hdu : ∀ k, ‖du k‖ ≤ s)
    (hc : ∀ i j k, |c i j k| ≤ M) :
    ‖∑ j, γs j (dh j - db j a - bx (du j)) +
        (1 / 2 : ℝ) • ∑ j, ∑ i, γs i (γ j (∑ k, c j i k • du k))‖ ≤
      36 * G ^ 2 * M ^ 2 * (1 + ‖a‖ + s) := by
  have ha := norm_nonneg a
  have hG0 : 0 ≤ G := by linarith
  have hM0 : 0 ≤ M := by linarith
  have t1 : ∀ j, ‖γs j (dh j - db j a - bx (du j))‖ ≤ G * (M * M * (1 + ‖a‖ + s)) := by
    intro j
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hγs j) ?_ (norm_nonneg _) hG0)
    calc ‖dh j - db j a - bx (du j)‖ ≤ ‖dh j‖ + ‖db j a‖ + ‖bx (du j)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M * M + M * M * ‖a‖ + M * s := by
          refine add_le_add (add_le_add (hdh j) ?_) ?_
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hdb j) ha)
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hbx (hdu j) (norm_nonneg _) hM0)
      _ ≤ M * M * (1 + ‖a‖ + s) := by
          nlinarith [mul_le_mul_of_nonneg_right (show M ≤ M * M by nlinarith) hs]
  have t0 : ∀ j i, ‖∑ k, c j i k • du k‖ ≤ 4 * (M * s) := by
    intro j i
    calc ‖∑ k, c j i k • du k‖ ≤ ∑ k, ‖c j i k • du k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 4, M * s := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hc j i k) (hdu k) (norm_nonneg _) hM0
      _ = 4 * (M * s) := by simp
  have t2 : ∀ j i, ‖γs i (γ j (∑ k, c j i k • du k))‖ ≤ G * (G * (4 * (M * s))) := by
    intro j i
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hγs i) ?_ (norm_nonneg _) hG0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hγ j) (t0 j i) (norm_nonneg _) hG0)
  have s1 : ‖∑ j, γs j (dh j - db j a - bx (du j))‖ ≤ 4 * (G * (M * M * (1 + ‖a‖ + s))) := by
    calc _ ≤ ∑ j, ‖γs j (dh j - db j a - bx (du j))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, G * (M * M * (1 + ‖a‖ + s)) := Finset.sum_le_sum fun j _ => t1 j
      _ = _ := by simp
  have s2 : ‖(1 / 2 : ℝ) • ∑ j, ∑ i, γs i (γ j (∑ k, c j i k • du k))‖ ≤
      1 / 2 * (4 * (4 * (G * (G * (4 * (M * s)))))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ j, ‖∑ i, γs i (γ j (∑ k, c j i k • du k))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, 4 * (G * (G * (4 * (M * s)))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc _ ≤ ∑ i, ‖γs i (γ j (∑ k, c j i k • du k))‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin 4, G * (G * (4 * (M * s))) := Finset.sum_le_sum fun i _ => t2 j i
            _ = _ := by simp
      _ = _ := by simp
  have hQ : 0 ≤ M * M * (1 + ‖a‖ + s) := by positivity
  have hGG : G ≤ G ^ 2 := by nlinarith
  have hMs : M * s ≤ M ^ 2 * (1 + ‖a‖ + s) := by nlinarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 4 * (G * (M * M * (1 + ‖a‖ + s))) + 1 / 2 * (4 * (4 * (G * (G * (4 * (M * s)))))) :=
        add_le_add s1 s2
    _ ≤ 4 * (G ^ 2 * (M * M * (1 + ‖a‖ + s))) + 32 * G ^ 2 * (M ^ 2 * (1 + ‖a‖ + s)) := by
        have h1 : G * (M * M * (1 + ‖a‖ + s)) ≤ G ^ 2 * (M * M * (1 + ‖a‖ + s)) :=
          mul_le_mul_of_nonneg_right hGG hQ
        have h2 : G ^ 2 * (M * s) ≤ G ^ 2 * (M ^ 2 * (1 + ‖a‖ + s)) :=
          mul_le_mul_of_nonneg_left hMs (by positivity)
        nlinarith [h1, h2]
    _ = 36 * G ^ 2 * M ^ 2 * (1 + ‖a‖ + s) := by ring
end

end LinearJetEstimates
end MonopoleEquations
