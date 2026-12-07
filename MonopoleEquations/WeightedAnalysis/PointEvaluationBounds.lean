import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlanePointEvaluation
open WeightedPuncturedPlane

theorem scaledJetNormSq_mono [Fact ScaledJetCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f originComplement) (z : ℂ) {j k : ℕ} (h : j ≤ k) : scaledJetNormSq j f z ≤ scaledJetNormSq k f z := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (((((Fact.out : ScaledJetCalculus) A A A n).1 f hf).2 z).2.1)

theorem scaledJetNormSq_nonneg [Fact ScaledJetCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f originComplement) (k : ℕ) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  ((((Fact.out : ScaledJetCalculus) A A A k).1 f hf).2 z).1

theorem scaledJetNormSq_zero [Fact ScaledJetCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f originComplement) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 :=
  ((((Fact.out : ScaledJetCalculus) A A A 0).1 f hf).2 z).2.2

theorem lengthScale_pos_and_one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < lengthScale z ∧ 1 ≤ slowWeight z :=
  ⟨((Fact.out : ScaleFunctionsProperties).2.2.1 z).1, ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1⟩

theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (p : ℝ) (k : ℕ) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z := by
  unfold weightedNormIntegrand
  have := lengthScale_pos_and_one_le_slowWeight z
  have := scaledJetNormSq_nonneg hf k z
  have : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by linarith) _
  positivity

theorem weightedNormSq_mono [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (p : ℝ) {j k : ℕ} (h : j ≤ k)
    (hj : Integrable (weightedNormIntegrand p j f)) (hk : Integrable (weightedNormIntegrand p k f)) : weightedNormSq p j f ≤ weightedNormSq p k f := by
  refine integral_mono hj hk fun z => ?_
  unfold weightedNormIntegrand
  have := lengthScale_pos_and_one_le_slowWeight z
  have : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by linarith) _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scaledJetNormSq_mono hf z h) this) (sq_nonneg _)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W} {s : InnerProductScale (rapidEquivariantSubmodule σ)}

theorem contDiffOn_val (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (u.2.1 0).contDiffOn

theorem integrable_weightedNormIntegrand [Fact ScaledDerivBoundedCalculus] (u : rapidEquivariantSubmodule σ) (p : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand p k u.1) :=
  (((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2 - p) u.1 (u.2.1 _)).2.2.2.2 p k (by linarith)

theorem exists_norm_apply_le_slowWeight_rpow_mul_levelNorm [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] (hs : IsStandardScale s) (m : ℕ)
    (hm : 4 ≤ m) : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, ∀ u : rapidEquivariantSubmodule σ,
      ‖u.1 z‖ ≤ C * slowWeight z ^ (-(m : ℝ)) * s.levelNorm m u := by
  obtain ⟨C1, hC1⟩ := ((Fact.out : ScaledJetPointwiseBound) W 0).2 (m : ℝ)
  obtain ⟨C2, hC2p, hC2⟩ := hs.exists_inner_self_comparable_weightedNormSq m
  set D := max C1 0 * C2 with hD
  have hD0 : 0 ≤ D := mul_nonneg (le_max_right _ _) hC2p.le
  refine ⟨√D, Real.sqrt_nonneg _, fun z hz u => ?_⟩
  have hsm := contDiffOn_val u
  have h1 := hC1 u.1 hsm (integrable_weightedNormIntegrand u _ _) z hz
  have hwn0 : 0 ≤ weightedNormSq (m : ℝ) (0 + 4) u.1 := integral_nonneg fun w => weightedNormIntegrand_nonneg hsm _ _ w
  have hmono : weightedNormSq (m : ℝ) (0 + 4) u.1 ≤ weightedNormSq (m : ℝ) m u.1 :=
    weightedNormSq_mono hsm _ (by omega) (integrable_weightedNormIntegrand u _ _) (integrable_weightedNormIntegrand u _ _)
  have hg := lengthScale_pos_and_one_le_slowWeight z
  have hr : 0 < slowWeight z := by linarith
  set r := slowWeight z ^ (m : ℝ) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos hr _
  have h2m : slowWeight z ^ (2 * (m : ℝ)) = r ^ 2 := by
    rw [mul_comm, Real.rpow_mul hr.le, Real.rpow_two]
  have key : (r * ‖u.1 z‖) ^ 2 ≤ D * s.innerForm m u u := by
    rw [mul_pow, ← h2m, ← scaledJetNormSq_zero hsm z]
    calc _ ≤ C1 * weightedNormSq (m : ℝ) (0 + 4) u.1 := h1
      _ ≤ max C1 0 * weightedNormSq (m : ℝ) (0 + 4) u.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hwn0
      _ ≤ max C1 0 * weightedNormSq (m : ℝ) m u.1 := mul_le_mul_of_nonneg_left hmono (le_max_right _ _)
      _ ≤ max C1 0 * (C2 * s.innerForm m u u) := mul_le_mul_of_nonneg_left (hC2 u).2 (le_max_right _ _)
      _ = D * s.innerForm m u u := by rw [hD]; ring
  have key2 : r * ‖u.1 z‖ ≤ √D * s.levelNorm m u := by
    calc r * ‖u.1 z‖ = √((r * ‖u.1 z‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(D * s.innerForm m u u) := Real.sqrt_le_sqrt key
      _ = √D * s.levelNorm m u := by rw [Real.sqrt_mul hD0]; rfl
  rw [Real.rpow_neg hr.le, ← hrdef]
  rw [mul_comm r] at key2
  calc ‖u.1 z‖ = ‖u.1 z‖ * r * r⁻¹ := by field_simp
    _ ≤ √D * s.levelNorm m u * r⁻¹ := mul_le_mul_of_nonneg_right key2 (inv_nonneg.2 hr0.le)
    _ = √D * r⁻¹ * s.levelNorm m u := by ring

def evalLinear (σ : W →L[ℝ] W) (z : ℂ) : rapidEquivariantSubmodule σ →ₗ[ℝ] W where
  toFun u := u.1 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAt_toCompletedLevel_and_norm_le_of_le (m : ℕ) (z : ℂ) (C : ℝ) (hC : 0 ≤ C) (hE : ∀ u, ‖s.toCompletedLevel m u‖ = s.levelNorm m u)
    (hd : DenseRange (s.toCompletedLevel m)) (hb : ∀ u : rapidEquivariantSubmodule σ, ‖u.1 z‖ ≤ C * s.levelNorm m u) :
    (∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) ∧ ‖evalAt s m z‖ ≤ C := by
  have := FiniteDimensional.complete ℝ W
  have hn : ∀ u, ‖evalLinear σ z u‖ ≤ C * ‖s.toCompletedLevel m u‖ := fun u => by rw [hE]; exact hb u
  have hex : ∃ T : s.CompletedLevel m →L[ℝ] W, ∀ u, T (s.toCompletedLevel m u) = u.1 z :=
    ⟨(evalLinear σ z).extendOfNorm (s.toCompletedLevel m), fun u => LinearMap.extendOfNorm_eq hd ⟨C, hn⟩ u⟩
  have hsp : ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z := by
    intro u; unfold evalAt; rw [dif_pos hex]; exact hex.choose_spec u
  have hev : evalAt s m z = (evalLinear σ z).extendOfNorm (s.toCompletedLevel m) :=
    (LinearMap.extendOfNorm_unique hd C hn (evalAt s m z) (LinearMap.ext fun u => hsp u)).symm
  refine ⟨hsp, ?_⟩
  rw [hev]; exact LinearMap.opNorm_extendOfNorm_le hd hC hn
end

end PuncturedPlanePointEvaluation
end MonopoleEquations
