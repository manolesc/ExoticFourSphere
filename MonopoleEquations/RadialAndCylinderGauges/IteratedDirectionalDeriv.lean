import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LocalDbarEstimates
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def basisOneI (b : Bool) : ℂ := if b then Complex.I else 1

noncomputable def iteratedDirectionalDeriv : (k : ℕ) → (Fin k → Bool) → (ℂ → A) → ℂ → A
  | 0, _, F => F
  | k + 1, w, F => fun z => fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) F) z (basisOneI (w 0))

lemma norm_basisOneI (b : Bool) : ‖basisOneI b‖ = 1 := by cases b <;> simp [basisOneI]

lemma contDiffAt_of_contDiffOn_of_isOpen {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ ∞ F z := hF.contDiffAt (hU.mem_nhds hz)

lemma contDiffAt_iteratedFDeriv {F : ℂ → A} {z : ℂ} (hF : ContDiffAt ℝ ∞ F z) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k F) z :=
  hF.iteratedFDeriv_right (by rw [show ((∞ : ℕ∞ω)) = ((⊤ : ℕ∞) : ℕ∞ω) from rfl]; exact_mod_cast le_top)

lemma iteratedDirectionalDeriv_eq_iteratedFDeriv {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) :
    ∀ (k : ℕ) (w : Fin k → Bool), ∀ z ∈ U, iteratedDirectionalDeriv k w F z = iteratedFDeriv ℝ k F z (fun i => basisOneI (w i)) := by
  intro k
  induction k with
  | zero => intro w z _; simp [iteratedDirectionalDeriv]
  | succ k ih =>
    intro w z hz
    have h1 : iteratedDirectionalDeriv k (Fin.tail w) F =ᶠ[𝓝 z] fun y => iteratedFDeriv ℝ k F y (fun i => basisOneI (Fin.tail w i)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun y hy => ih _ y hy)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k F) z :=
      (contDiffAt_iteratedFDeriv (contDiffAt_of_contDiffOn_of_isOpen hF hU hz) k).differentiableAt (by simp)
    show fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) F) z (basisOneI (w 0)) = _
    rw [h1.fderiv_eq, iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hd]
    rfl

lemma contDiffOn_iteratedDirectionalDeriv {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (k : ℕ) (w : Fin k → Bool) :
    ContDiffOn ℝ ∞ (iteratedDirectionalDeriv k w F) U := by
  have : ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ k F y (fun i => basisOneI (w i))) U := by
    intro y hy
    exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℂ) A (fun i => basisOneI (w i))).contDiff.contDiffAt).comp y
      (contDiffAt_iteratedFDeriv (contDiffAt_of_contDiffOn_of_isOpen hF hU hy) k)).contDiffWithinAt
  exact this.congr (fun y hy => iteratedDirectionalDeriv_eq_iteratedFDeriv hF hU k w y hy)

lemma norm_iteratedDirectionalDeriv_le {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (k : ℕ)
    (w : Fin k → Bool) {z : ℂ} (hz : z ∈ U) : ‖iteratedDirectionalDeriv k w F z‖ ≤ iteratedFDerivNorm k F z := by
  rw [iteratedDirectionalDeriv_eq_iteratedFDeriv hF hU k w z hz]
  refine ((iteratedFDeriv ℝ k F z).le_opNorm _).trans ?_
  simp [norm_basisOneI]

lemma norm_le_sum_norm_apply_basisOneI {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ) A) :
    ‖T‖ ≤ ∑ w : Fin k → Bool, ‖T (fun i => basisOneI (w i))‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : m = fun i => ∑ b : Bool, (if b then (m i).im else (m i).re) • basisOneI b := by
    funext i; simp [basisOneI]; conv_lhs => rw [← Complex.re_add_im (m i)]
    ring
  have h2 : T m = ∑ r : Fin k → Bool, (∏ i, (if r i then (m i).im else (m i).re)) • T (fun i => basisOneI (r i)) := by
    conv_lhs => rw [hm]
    rw [T.map_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← T.map_smul_univ]
  rw [h2, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
  cases r i
  · simpa using Complex.abs_re_le_norm (m i)
  · simpa using Complex.abs_im_le_norm (m i)

lemma iteratedFDerivNorm_le_sum_norm_iteratedDirectionalDeriv {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (k : ℕ) {z : ℂ}
    (hz : z ∈ U) : iteratedFDerivNorm k F z ≤ ∑ w : Fin k → Bool, ‖iteratedDirectionalDeriv k w F z‖ := by
  refine (norm_le_sum_norm_apply_basisOneI _).trans (le_of_eq (Finset.sum_congr rfl (fun w _ => ?_)))
  rw [iteratedDirectionalDeriv_eq_iteratedFDeriv hF hU k w z hz]

lemma norm_iteratedDirectionalDeriv_succ_le (F : ℂ → A) (k : ℕ) (w : Fin (k + 1) → Bool) (z : ℂ) :
    ‖iteratedDirectionalDeriv (k + 1) w F z‖ ≤ iteratedFDerivNorm 1 (iteratedDirectionalDeriv k (Fin.tail w) F) z := by
  show ‖fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) F) z (basisOneI (w 0))‖ ≤ _
  rw [iteratedFDerivNorm, norm_iteratedFDeriv_one]
  simpa [norm_basisOneI] using (fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) F) z).le_opNorm (basisOneI (w 0))

lemma iteratedDirectionalDeriv_congr {F G : ℂ → A} {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, F z = G z) :
    ∀ (k : ℕ) (w : Fin k → Bool), ∀ z ∈ U, iteratedDirectionalDeriv k w F z = iteratedDirectionalDeriv k w G z := by
  intro k
  induction k with
  | zero => intro w z hz; exact h z hz
  | succ k ih =>
    intro w z hz
    show fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) F) z (basisOneI (w 0)) = fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) G) z (basisOneI (w 0))
    have h1 : iteratedDirectionalDeriv k (Fin.tail w) F =ᶠ[𝓝 z] iteratedDirectionalDeriv k (Fin.tail w) G :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun y hy => ih (Fin.tail w) y hy)
    rw [h1.fderiv_eq]

lemma continuousOn_iteratedFDerivNorm {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (k : ℕ) :
    ContinuousOn (fun x => iteratedFDerivNorm k F x) U := fun z hz =>
  (contDiffAt_iteratedFDeriv (contDiffAt_of_contDiffOn_of_isOpen hF hU hz) k).continuousAt.norm.continuousWithinAt

end
end LocalDbarEstimates
end MonopoleEquations
