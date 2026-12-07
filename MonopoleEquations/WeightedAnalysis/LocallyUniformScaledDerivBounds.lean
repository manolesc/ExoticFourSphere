import MonopoleEquations.WeightedAnalysis.JointlySmoothFamilies
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {A A' A'' X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

def IsLocallyUniformlyScaledDerivBounded (p : ℝ) (β : ℝ → ℂ → X) : Prop :=
  ∀ (k : ℕ) (T : ℝ), ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement, scaledJetNormSq k (β t) z ≤ C * slowWeight z ^ (2 * p)

theorem isScaledDerivBoundedFamily_iff {p : ℝ} {β : ℝ → ℂ → X} : IsScaledDerivBoundedFamily p β ↔ IsJointlySmooth β ∧ ∀ i, IsLocallyUniformlyScaledDerivBounded p (timeDeriv^[i] β) := by
  have e : ∀ i t, (fun w => iteratedDeriv i (fun s => β s w) t) = (timeDeriv^[i] β) t :=
    fun i t => funext fun w => iteratedDeriv_eq_timeDeriv_iterate β i t w
  constructor
  · intro h
    refine ⟨h.contDiffOn, fun i k T => ?_⟩
    obtain ⟨C, hC⟩ := h.scaledJetNormSq_iteratedDeriv_le i k T
    exact ⟨C, fun t ht z hz => by rw [← e]; exact hC t ht z hz⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i k T => ?_⟩
    obtain ⟨C, hC⟩ := h2 i k T
    exact ⟨C, fun t ht z hz => by rw [e]; exact hC t ht z hz⟩

theorem exists_scaledJetNormSq_le_slowWeight_pow (hW : ScaleFunctionsProperties) {p : ℝ} {β : ℝ → ℂ → X} (h : IsLocallyUniformlyScaledDerivBounded p β) (k : ℕ) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ z ∈ originComplement, scaledJetNormSq k (β t) z ≤ C * slowWeight z ^ (2 * p) := by
  obtain ⟨C, hC⟩ := h k T
  exact ⟨max C 0, le_max_right _ _, fun t ht z hz => (hC t ht z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (slowWeight_rpow_pos hW z _).le)⟩

theorem isLocallyUniformlyScaledDerivBounded_congr (hJ : ScaledJetCalculus) {p : ℝ} {β β' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') (hU : IsLocallyUniformlyScaledDerivBounded p β) : IsLocallyUniformlyScaledDerivBounded p β' := by
  intro k T
  obtain ⟨C, hC⟩ := hU k T
  exact ⟨C, fun t ht z hz => by rw [← scaledJetNormSq_congr_of_eqOn hJ k (h t) hz]; exact hC t ht z hz⟩

theorem isLocallyUniformlyScaledDerivBounded_mono (hW : ScaleFunctionsProperties) {p q : ℝ} (hpq : p ≤ q) {β : ℝ → ℂ → X} (hU : IsLocallyUniformlyScaledDerivBounded p β) : IsLocallyUniformlyScaledDerivBounded q β := by
  intro k T
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU k T
  exact ⟨C, fun t ht z hz => (hCf t ht z hz).trans
    (mul_le_mul_of_nonneg_left (slowWeight_rpow_le_rpow_of_le hW z (by linarith)) hC)⟩

theorem isLocallyUniformlyScaledDerivBounded_add (hW : ScaleFunctionsProperties) {p : ℝ} {β β' : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (hβ' : IsJointlySmooth β') (hU : IsLocallyUniformlyScaledDerivBounded p β)
    (hU' : IsLocallyUniformlyScaledDerivBounded p β') : IsLocallyUniformlyScaledDerivBounded p fun t z => β t z + β' t z := by
  intro k T
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU k T
  obtain ⟨D, hD, hDf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU' k T
  refine ⟨2 * C + 2 * D, fun t ht z hz => ?_⟩
  refine le_trans (scaledJetNormSq_add_le (hβ.contDiffOn_fixedTime t) (hβ'.contDiffOn_fixedTime t) k hz) ?_
  have := hCf t ht z hz
  have := hDf t ht z hz
  linarith

theorem isLocallyUniformlyScaledDerivBounded_clm_comp (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A') {p : ℝ} {β : ℝ → ℂ → A} (hβ : IsJointlySmooth β)
    (hU : IsLocallyUniformlyScaledDerivBounded p β) : IsLocallyUniformlyScaledDerivBounded p fun t z => L (β t z) := by
  intro k T
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU k T
  exact ⟨‖L‖ ^ 2 * C, fun t ht z hz => ((hJ A A' A' k).2.2.2.2.1 L (β t) (hβ.contDiffOn_fixedTime t) z hz).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hCf t ht z hz) (sq_nonneg _))⟩

def lengthScaleSmulDeriv (β : ℝ → ℂ → X) : ℝ → ℂ → (ℂ →L[ℝ] X) := fun t z => lengthScale z • planeFDeriv β t z

theorem isLocallyUniformlyScaledDerivBounded_lengthScaleSmulDeriv (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {β : ℝ → ℂ → A} (hβ : IsJointlySmooth β) (hU : IsLocallyUniformlyScaledDerivBounded p β) :
    IsLocallyUniformlyScaledDerivBounded p (lengthScaleSmulDeriv β) := by
  intro k T
  obtain ⟨C0, hC0⟩ := (hJ A A A k).2.2.2.2.2.1
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU (k + 1) T
  refine ⟨max C0 0 * C, fun t ht z hz => ?_⟩
  have h1 := (hC0 (β t) (hβ.contDiffOn_fixedTime t) z hz).1
  calc scaledJetNormSq k (lengthScaleSmulDeriv β t) z ≤ C0 * scaledJetNormSq (k + 1) (β t) z := h1
    _ ≤ max C0 0 * scaledJetNormSq (k + 1) (β t) z := mul_le_mul_of_nonneg_right (le_max_left _ _) (scaledJetNormSq_nonneg _ _ _)
    _ ≤ max C0 0 * (C * slowWeight z ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left (hCf t ht z hz) (le_max_right _ _)
    _ = _ := by ring

theorem scaledJetNormSq_bilinear_le (hJ : ScaledJetCalculus) (L : A →L[ℝ] A' →L[ℝ] A'') (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (f : ℂ → A) (g : ℂ → A'), ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * (scaledJetNormSq k f z * scaledJetNormSq k g z) := by
  obtain ⟨C0, hC0⟩ := (hJ A A' A'' k).2.2.2.1 L
  refine ⟨max C0 0 * (k + 1), by positivity, fun f g hf hg z hz => ?_⟩
  have hs : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z ≤ (k + 1) * (scaledJetNormSq k f z * scaledJetNormSq k g z) := by
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq k f z * scaledJetNormSq k g z :=
          Finset.sum_le_sum fun i hi => mul_le_mul (scaledJetNormSq_mono (by simp at hi; omega) f z)
            (scaledJetNormSq_mono (by omega) g z) (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
      _ = _ := by simp
  calc _ ≤ C0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z := hC0 f g hf hg z hz
    _ ≤ max C0 0 * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
    _ ≤ max C0 0 * ((k + 1) * (scaledJetNormSq k f z * scaledJetNormSq k g z)) := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
    _ = _ := by ring

theorem isLocallyUniformlyScaledDerivBounded_bilinear (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {β : ℝ → ℂ → A}
    {β' : ℝ → ℂ → A'} (hβ : IsJointlySmooth β) (hβ' : IsJointlySmooth β') (hU : IsLocallyUniformlyScaledDerivBounded p β) (hU' : IsLocallyUniformlyScaledDerivBounded q β') :
    IsLocallyUniformlyScaledDerivBounded (p + q) fun t z => L (β t z) (β' t z) := by
  intro k T
  obtain ⟨C0, hC0, hC0f⟩ := scaledJetNormSq_bilinear_le hJ L k
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU k T
  obtain ⟨D, hD, hDf⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hU' k T
  refine ⟨C0 * (C * D), fun t ht z hz => ?_⟩
  calc _ ≤ C0 * (scaledJetNormSq k (β t) z * scaledJetNormSq k (β' t) z) := hC0f (β t) (β' t) (hβ.contDiffOn_fixedTime t) (hβ'.contDiffOn_fixedTime t) z hz
    _ ≤ C0 * ((C * slowWeight z ^ (2 * p)) * (D * slowWeight z ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hCf t ht z hz) (hDf t ht z hz) (scaledJetNormSq_nonneg _ _ _)
          (mul_nonneg hC (slowWeight_rpow_pos hW z _).le)) hC0
    _ = _ := by rw [slowWeight_rpow_two_mul_add hW]; ring

theorem timeDeriv_add {β β' : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (hβ' : IsJointlySmooth β') :
    EqOnPuncturedPlane (timeDeriv fun t z => β t z + β' t z) (fun t z => timeDeriv β t z + timeDeriv β' t z) := fun t w hw =>
  ((hβ.hasDerivAt_timeDeriv t hw).add (hβ'.hasDerivAt_timeDeriv t hw)).deriv

theorem IsJointlySmooth.add {β β' : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (hβ' : IsJointlySmooth β') : IsJointlySmooth fun t z => β t z + β' t z :=
  ContDiffOn.add hβ hβ'

theorem iterate_timeDeriv_add {β β' : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (hβ' : IsJointlySmooth β') (i : ℕ) :
    EqOnPuncturedPlane (timeDeriv^[i] fun t z => β t z + β' t z) (fun t z => (timeDeriv^[i] β) t z + (timeDeriv^[i] β') t z) := by
  induction i with
  | zero => exact EqOnPuncturedPlane.refl_family
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact (timeDeriv_congr ih).trans_family (timeDeriv_add (hβ.timeDeriv_iterate i) (hβ'.timeDeriv_iterate i))

theorem timeDeriv_clm_comp (L : A →L[ℝ] A') {β : ℝ → ℂ → A} (hβ : IsJointlySmooth β) :
    EqOnPuncturedPlane (timeDeriv fun t z => L (β t z)) (fun t z => L (timeDeriv β t z)) := by
  intro t w hw
  have h := (hasDerivAt_const t L).clm_apply (hβ.hasDerivAt_timeDeriv t hw)
  show deriv (fun s => L (β s w)) t = L (timeDeriv β t w)
  rw [h.deriv]; simp

theorem IsJointlySmooth.clm_comp (L : A →L[ℝ] A') {β : ℝ → ℂ → A} (hβ : IsJointlySmooth β) : IsJointlySmooth fun t z => L (β t z) :=
  L.contDiff.comp_contDiffOn hβ

theorem iterate_timeDeriv_clm_comp (L : A →L[ℝ] A') {β : ℝ → ℂ → A} (hβ : IsJointlySmooth β) (i : ℕ) :
    EqOnPuncturedPlane (timeDeriv^[i] fun t z => L (β t z)) (fun t z => L ((timeDeriv^[i] β) t z)) := by
  induction i with
  | zero => exact EqOnPuncturedPlane.refl_family
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact (timeDeriv_congr ih).trans_family (timeDeriv_clm_comp L (hβ.timeDeriv_iterate i))

theorem IsJointlySmooth.scaledDeriv (hW : ScaleFunctionsProperties) {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) : IsJointlySmooth (lengthScaleSmulDeriv β) :=
  ((hW.2.2.2.2.2.1 : IsWeight lengthScale).contDiffOn.comp contDiffOn_snd fun q hq => hq.2).smul hβ.fderiv_plane

theorem timeDeriv_lengthScaleSmulDeriv {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) : EqOnPuncturedPlane (timeDeriv (lengthScaleSmulDeriv β)) (lengthScaleSmulDeriv (timeDeriv β)) := by
  intro t w hw
  have h : HasDerivAt (fun s => lengthScale w • planeFDeriv β s w) (lengthScale w • timeDeriv (planeFDeriv β) t w) t :=
    (hβ.fderiv_plane.hasDerivAt_timeDeriv t hw).const_smul (lengthScale w)
  show deriv (fun s => lengthScale w • planeFDeriv β s w) t = lengthScale w • planeFDeriv (timeDeriv β) t w
  rw [h.deriv, timeDeriv_planeFDeriv_comm hβ t hw]

theorem iterate_timeDeriv_lengthScaleSmulDeriv {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (i : ℕ) : EqOnPuncturedPlane (timeDeriv^[i] (lengthScaleSmulDeriv β)) (lengthScaleSmulDeriv (timeDeriv^[i] β)) := by
  induction i with
  | zero => exact EqOnPuncturedPlane.refl_family
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact (timeDeriv_congr ih).trans_family (timeDeriv_lengthScaleSmulDeriv (hβ.timeDeriv_iterate i))

theorem IsJointlySmooth.bilinear (L : A →L[ℝ] A' →L[ℝ] A'') {β : ℝ → ℂ → A} {β' : ℝ → ℂ → A'} (hβ : IsJointlySmooth β)
    (hβ' : IsJointlySmooth β') : IsJointlySmooth fun t z => L (β t z) (β' t z) :=
  (L.contDiff.comp_contDiffOn hβ).clm_apply hβ'

theorem timeDeriv_bilinear (L : A →L[ℝ] A' →L[ℝ] A'') {β : ℝ → ℂ → A} {β' : ℝ → ℂ → A'} (hβ : IsJointlySmooth β)
    (hβ' : IsJointlySmooth β') : EqOnPuncturedPlane (timeDeriv fun t z => L (β t z) (β' t z))
      (fun t z => L (timeDeriv β t z) (β' t z) + L (β t z) (timeDeriv β' t z)) := by
  intro t w hw
  have h := ((hasDerivAt_const t L).clm_apply (hβ.hasDerivAt_timeDeriv t hw)).clm_apply
    (hβ'.hasDerivAt_timeDeriv t hw)
  show deriv (fun s => L (β s w) (β' s w)) t = L (timeDeriv β t w) (β' t w) + L (β t w) (timeDeriv β' t w)
  rw [h.deriv]; simp

end TameFamilyCalculus
end MonopoleEquations
