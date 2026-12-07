import MonopoleEquations.BubblingCompactness.PerturbationScaleUniformBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationScaleBounds

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sq_norm_le_iteratedCovariantDerivNormSq (e : Frame) (Γ : Connection W) (J : List (Fin 4)) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ J u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ J.length u x := by
  unfold iteratedCovariantDerivNormSq
  have := Finset.single_le_sum (f := fun I : Fin J.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ J.get)
  simpa [List.ofFn_get] using this

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (n : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ n u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sq_norm_covDeriv_fieldStrength_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i j : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  unfold LocalConfiguration.jetNormSq
  have h1 := sq_norm_le_iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x
  have h2 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x ≤
      ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h3 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h4 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (I.length + 1) D.spinor x
  linarith

theorem sq_norm_covDeriv_spinor_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (J : List (Fin 4)) (n : ℕ)
    (hJ : J.length = n + 1) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) J D.spinor x‖ ^ 2 ≤ D.jetNormSq P n x := by
  unfold LocalConfiguration.jetNormSq
  have h1 := sq_norm_le_iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) J D.spinor x
  rw [hJ] at h1
  have h3 : 0 ≤ ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) n (D.fieldStrengthComponent i' j') x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  linarith

theorem le_sqrt_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b) : a ≤ √b :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem le_pow_of_sq_le_pow_two_mul {a t : ℝ} {n : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : a ^ 2 ≤ t ^ (2 * n)) :
    a ≤ t ^ n := by
  rw [mul_comm, pow_mul] at h
  exact (pow_le_pow_iff_left₀ ha (pow_nonneg ht n) two_ne_zero).1 h

theorem le_mul_pow_of_le_const_mul_pow {a A C t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : a ≤ A * t ^ n) (hAC : A ≤ C) (hC : 1 ≤ C)
    (ht : 0 ≤ t) : a ≤ (C * t) ^ n := by
  rw [mul_pow]
  have h1 : C ≤ C ^ n := le_self_pow₀ hC (by omega)
  have h2 : 0 ≤ t ^ n := pow_nonneg ht n
  nlinarith

def scalingExponent (k : ℕ) : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 1)

def perturbationScale (B t : ℝ) (k : ℕ) : ℝ := B * t ^ scalingExponent k

theorem scalingExponent_nonneg (k : ℕ) : 0 ≤ scalingExponent k := by unfold scalingExponent; positivity

theorem rpow_scalingExponent_pow {t : ℝ} (ht : 1 ≤ t) (k m : ℕ) : (t ^ scalingExponent k) ^ m = t ^ (scalingExponent k * m) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]

theorem one_le_rpow_scalingExponent {t : ℝ} (ht : 1 ≤ t) (k : ℕ) : 1 ≤ t ^ scalingExponent k := Real.one_le_rpow ht (scalingExponent_nonneg k)

theorem rpow_le_rpow_of_exponent_le {t : ℝ} (ht : 1 ≤ t) {a b : ℝ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  Real.rpow_le_rpow_of_exponent_le ht h

theorem pow_eq_rpow_natCast {t : ℝ} (n : ℕ) : t ^ n = t ^ (n : ℝ) := (Real.rpow_natCast t n).symm

theorem one_le_perturbationScale {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k : ℕ) : 1 ≤ perturbationScale B t k := by
  unfold perturbationScale; nlinarith [one_le_rpow_scalingExponent ht k]

theorem le_perturbationScale_pow {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k j : ℕ) (hj : 1 ≤ j) : B ≤ perturbationScale B t k ^ j := by
  have h1 : B ≤ perturbationScale B t k := by unfold perturbationScale; nlinarith [one_le_rpow_scalingExponent ht k]
  exact h1.trans (le_self_pow₀ (one_le_perturbationScale hB ht k) (by omega))

theorem rpow_scalingExponent_mul_le_perturbationScale_pow {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k m : ℕ) :
    t ^ (scalingExponent k * m) ≤ perturbationScale B t k ^ m := by
  unfold perturbationScale
  rw [mul_pow, rpow_scalingExponent_pow ht]
  have h1 : 1 ≤ B ^ m := one_le_pow₀ hB
  have h2 : 0 ≤ t ^ (scalingExponent k * m) := Real.rpow_nonneg (by linarith) _
  nlinarith

theorem pow_add_two_le_perturbationScale_pow_succ {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k : ℕ) : t ^ (k + 2) ≤ perturbationScale B t k ^ (k + 1) := by
  refine le_trans (le_of_eq ?_) (rpow_scalingExponent_mul_le_perturbationScale_pow hB ht k (k + 1))
  rw [pow_eq_rpow_natCast]
  congr 1
  unfold scalingExponent; push_cast; field_simp

theorem pow_add_three_le_perturbationScale_pow_add_two {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k : ℕ) : t ^ (k + 3) ≤ perturbationScale B t k ^ (k + 2) := by
  refine le_trans ?_ (rpow_scalingExponent_mul_le_perturbationScale_pow hB ht k (k + 2))
  rw [pow_eq_rpow_natCast]
  apply rpow_le_rpow_of_exponent_le ht
  unfold scalingExponent; push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem perturbationScale_pow_le {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) (k m : ℕ) (hm : m ≤ k + 2) :
    perturbationScale B t k ^ m ≤ B ^ m * t ^ (m + 2) := by
  unfold perturbationScale
  rw [mul_pow, rpow_scalingExponent_pow ht]
  have hB' : 0 ≤ B ^ m := pow_nonneg (by linarith) m
  refine mul_le_mul_of_nonneg_left ?_ hB'
  rw [pow_eq_rpow_natCast]
  apply rpow_le_rpow_of_exponent_le ht
  unfold scalingExponent; push_cast
  have hm' : (m : ℝ) ≤ k + 2 := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
open IteratedCovariantDerivProductBound

theorem covariantDerivAlong_clm_comp (e : Frame) {Γ : Connection W} {Γ' : Connection W'} (L : W →L[ℝ] W')
    (hL : ∀ y i w, Γ' y i (L w) = L (Γ y i w)) (i : Fin 4) {u : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : covariantDerivAlong e Γ' i (fun y => L (u y)) x = L (covariantDerivAlong e Γ i u x) := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_comp' x L.differentiableAt hu, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.coe_comp', Function.comp_apply, map_add, hL]

theorem iteratedCovariantDerivAlong_clm_comp_eqOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W} {Γ' : Connection W'}
    (hΓ : ContDiffOn ℝ ∞ Γ U) (L : W →L[ℝ] W') (hL : ∀ y i w, Γ' y i (L w) = L (Γ y i w))
    (I : List (Fin 4)) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    EqOn (iteratedCovariantDerivAlong e Γ' I (fun y => L (u y))) (fun y => L (iteratedCovariantDerivAlong e Γ I u y)) U := by
  induction I with
  | nil => intro x _; rfl
  | cons i I ih =>
    intro x hx
    simp only [iteratedCovariantDerivAlong]
    rw [covariantDerivAlong_congr_of_eqOn he.isOpen Γ' i ih hx]
    exact covariantDerivAlong_clm_comp e L hL i (((contDiffOn_iteratedCovariantDerivAlong he hΓ I hu).differentiableOn (by simp)).differentiableAt
      (he.isOpen.mem_nhds hx))

theorem iteratedCovariantDerivAlong_zero (e : Frame) (Γ : Connection W) (I : List (Fin 4)) :
    iteratedCovariantDerivAlong e Γ I (fun _ => (0 : W)) = fun _ => 0 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    simp [iteratedCovariantDerivAlong, ih, covariantDerivAlong, Frame.directionalDeriv]

theorem iteratedCovariantDerivAlong_sum_eqOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) (I : List (Fin 4)) {κ : Type} [DecidableEq κ] (S : Finset κ)
    (f : κ → RealFourSpace → W) (hf : ∀ a ∈ S, ContDiffOn ℝ ∞ (f a) U) :
    EqOn (iteratedCovariantDerivAlong e Γ I (fun y => ∑ a ∈ S, f a y)) (fun y => ∑ a ∈ S, iteratedCovariantDerivAlong e Γ I (f a) y) U := by
  induction S using Finset.induction_on with
  | empty => intro x _; simp [iteratedCovariantDerivAlong_zero]
  | insert a S ha ih =>
    intro x hx
    have hfa := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ b ∈ S, ContDiffOn ℝ ∞ (f b) U := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [iteratedCovariantDerivAlong_add he hΓ I hfa (ContDiffOn.sum fun b hb => hfS b hb) hx]
    dsimp only
    rw [ih hfS hx]
end

end PerturbationScaleBounds
end MonopoleEquations
