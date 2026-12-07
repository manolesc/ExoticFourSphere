import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

theorem sq_add_le_four_mul_add_mul_add {g g' P P' Q Q' : ℝ} (hP : 0 ≤ P) (hP' : 0 ≤ P') (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (h : g ^ 2 ≤ 4 * P * Q) (h' : g' ^ 2 ≤ 4 * P' * Q') :
    (g + g') ^ 2 ≤ 4 * (P + P') * (Q + Q') := by
  have h1 : (g * g') ^ 2 ≤ (4 * P * Q) * (4 * P' * Q') := by
    rw [mul_pow]; exact mul_le_mul h h' (sq_nonneg _) (by positivity)
  have key : (g * g') ^ 2 ≤ (2 * (P * Q' + P' * Q)) ^ 2 := by
    nlinarith [sq_nonneg (P * Q' - P' * Q)]
  have h2 : |g * g'| ≤ |2 * (P * Q' + P' * Q)| := sq_le_sq.mp key
  rw [abs_of_nonneg (show (0:ℝ) ≤ 2 * (P * Q' + P' * Q) by positivity)] at h2
  nlinarith [le_abs_self (g * g')]

theorem sq_sum_le_four_mul_sum_mul_sum {ι : Type*} (S : Finset ι) (g P Q : ι → ℝ) (hP : ∀ a ∈ S, 0 ≤ P a)
    (hQ : ∀ a ∈ S, 0 ≤ Q a) (h : ∀ a ∈ S, g a ^ 2 ≤ 4 * P a * Q a) :
    (∑ a ∈ S, g a) ^ 2 ≤ 4 * (∑ a ∈ S, P a) * (∑ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact sq_add_le_four_mul_add_mul_add (hP a (by simp)) (Finset.sum_nonneg fun b hb => hP b (by simp [hb]))
      (hQ a (by simp)) (Finset.sum_nonneg fun b hb => hQ b (by simp [hb])) (h a (by simp))
      (ih (fun b hb => hP b (by simp [hb])) (fun b hb => hQ b (by simp [hb]))
        (fun b hb => h b (by simp [hb])))

theorem sum_sum_ofFn_cons {m : ℕ} (f : List (Fin 4) → ℝ) :
    ∑ i : Fin 4, ∑ I : Fin m → Fin 4, f (i :: List.ofFn I) =
      ∑ J : Fin (m + 1) → Fin 4, f (List.ofFn J) := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

theorem directionalDeriv_finset_sum {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {ι : Type*} (S : Finset ι)
    (f : ι → RealFourSpace → ℝ) (hf : ∀ a ∈ S, ContDiffOn ℝ ∞ (f a) U) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, e.directionalDeriv i (f a) x := by
  unfold Frame.directionalDeriv
  rw [fderiv_fun_sum fun a ha => ((hf a ha).differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hx)]
  simp

theorem directionalDeriv_add {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (f g : RealFourSpace → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  unfold Frame.directionalDeriv
  rw [fderiv_fun_add ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))
    ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))]
  rfl

theorem directionalDeriv_zero (e : Frame) (i : Fin 4) : e.directionalDeriv i (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext y; simp [Frame.directionalDeriv]

theorem frameSumSecondDeriv_zero (e : Frame) (x : RealFourSpace) : frameSumSecondDeriv e (fun _ => (0 : ℝ)) x = 0 := by
  simp [frameSumSecondDeriv, directionalDeriv_zero]

theorem frameSumSecondDeriv_finset_sum (hLB : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {ι : Type*}
    (S : Finset ι) (f : ι → RealFourSpace → ℝ) (hf : ∀ a ∈ S, ContDiffOn ℝ ∞ (f a) U) {x : RealFourSpace}
    (hx : x ∈ U) : frameSumSecondDeriv e (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, frameSumSecondDeriv e (f a) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using frameSumSecondDeriv_zero e x
  | insert a S ha ih =>
    have hS : ContDiffOn ℝ ∞ (fun y => ∑ b ∈ S, f b y) U :=
      ContDiffOn.sum fun b hb => hf b (by simp [hb])
    have := ((hLB e U he).2.1 (f a) _ (hf a (by simp)) hS x hx).2
    simp only [Finset.sum_insert ha]
    rw [this, ih fun b hb => hf b (by simp [hb])]

end PointwiseCovariantJetEstimates
end MonopoleEquations
