import MonopoleEquations.CuspNeckDensities.CuspChartPhaseForm
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (S : ι → Set E)

lemma hasUniformDerivBounds_of_weight_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w w' : ι → ℝ} {g : ι → E → A}
    (h : HasUniformDerivBounds k S w g) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, w i ≤ C * w' i) : HasUniformDerivBounds k S w' g :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (A := A) (B := A) (D := A) k S w w').2.2.1 g k S h le_rfl (fun _ => subset_rfl)
    ⟨C, hC, fun i _ => hw i⟩

lemma hasUniformDerivBounds_add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w : ι → ℝ} {g g' : ι → E → A}
    (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) :=
  ((uniformDerivBoundsClosedUnderAlgebra_holds (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1

lemma hasUniformDerivBounds_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ι → E → A} (c : ι → ℝ)
    (h : HasUniformDerivBounds k S 1 g) (C : ℝ) (hC : ∀ i, |c i| ≤ C) : HasUniformDerivBounds k S 1 (fun i x => c i • g i x) := by
  have := (uniformDerivBoundsClosedUnderAlgebra_holds (A := A) (B := A) (D := A) k S 1 1).2.2.2.2.2.2.2.2.2.2.1 g c h
  exact hasUniformDerivBounds_of_weight_le k S this (max C 0) (le_max_right _ _) (fun i => by
    simp only [Pi.one_apply, mul_one]; exact (hC i).trans (le_max_left _ _))

lemma hasUniformDerivBounds_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ι → A) (C : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ C) : HasUniformDerivBounds k S 1 (fun i _ => c i) :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (A := A) (B := A) (D := A) k S 1 1).1 c ⟨C, fun i => by simpa using hc i⟩ (fun _ => zero_le_one)

lemma hasUniformDerivBounds_const_add_clm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ι → A) (L : ι → (E →L[ℝ] A)) (C : ℝ)
    (hL : ∀ i, ‖L i‖ ≤ C)
    (hc : ∀ i, ∀ x ∈ S i, ‖c i + L i x‖ ≤ C) : HasUniformDerivBounds k S 1 (fun i x => c i + L i x) :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (A := A) (B := A) (D := A) k S 1 1).2.1 c L ⟨C, fun i => by
    simp only [Pi.one_apply, mul_one]; exact ⟨hL i, hc i⟩⟩ (fun _ => zero_le_one)

lemma hasUniformDerivBounds_log {g : ι → E → ℝ} (h : HasUniformDerivBounds k S 1 g) (c : ℝ) (hc : 0 < c) (hg : ∀ i, ∀ x ∈ S i, c ≤ g i x) :
    HasUniformDerivBounds k S 1 (fun i x => Real.log (g i x)) :=
  ((uniformDerivBoundsSpecialFunctions_holds k S 1 c hc).1 g h hg).1

lemma hasUniformDerivBounds_comp_of_isCompact (K : Set ℝ) (F : ℝ → ℝ) (g : ι → E → ℝ) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y)
    (h : HasUniformDerivBounds k S 1 g) (hm : ∀ i, MapsTo (g i) (S i) K) : HasUniformDerivBounds k S 1 (fun i => F ∘ g i) :=
  ((uniformDerivBoundsClosedUnderComp_holds (A := ℝ) (B := ℝ) k S 1).2.1 K F g g hK hF h hm).1

end

def CuspParameter : Type := {p : ℝ × ℝ × ℝ // (p.1 = 1 ∨ p.1 = -1) ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 1 / 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 2}

lemma neckRadiusFactor_pos : 0 < neckRadiusFactor := by norm_num [neckRadiusFactor]

lemma CuspParameter.abs_sign_eq_one (p : CuspParameter) : |p.1.1| = 1 := by rcases p.2.1 with h | h <;> rw [h] <;> simp

lemma hasUniformDerivBounds_one_sub_mul_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (S : Set E) (hS1 : ∀ x ∈ S, |ℓ x| ≤ 1) :
    HasUniformDerivBounds k (fun _ : CuspParameter => S) 1 (fun p x => 1 - 2 * p.1.1 * neckRadiusFactor * ℓ x) ∧
      ∀ p : CuspParameter, ∀ x ∈ S, 1 - 2 * neckRadiusFactor ≤ 1 - 2 * p.1.1 * neckRadiusFactor * ℓ x ∧ 1 - 2 * p.1.1 * neckRadiusFactor * ℓ x ≤ 1 + 2 * neckRadiusFactor := by
  have hb : ∀ p : CuspParameter, ∀ x ∈ S, |2 * p.1.1 * neckRadiusFactor * ℓ x| ≤ 2 * neckRadiusFactor := fun p x hx => by
    rw [abs_mul, abs_mul, abs_mul, CuspParameter.abs_sign_eq_one, abs_of_pos neckRadiusFactor_pos, abs_two]
    have := hS1 x hx; have := neckRadiusFactor_pos; nlinarith
  refine ⟨?_, fun p x hx => by have := abs_le.mp (hb p x hx); constructor <;> linarith⟩
  have h := hasUniformDerivBounds_const_add_clm k (fun _ : CuspParameter => S) (fun _ => (1 : ℝ)) (fun p => (-(2 * p.1.1 * neckRadiusFactor)) • ℓ) 2
    (fun p => by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, CuspParameter.abs_sign_eq_one, abs_of_pos neckRadiusFactor_pos, abs_two]
      have := neckRadiusFactor_pos; have : 2 * 1 * neckRadiusFactor ≤ 1 := by norm_num [neckRadiusFactor]
      nlinarith [norm_nonneg ℓ])
    (fun p x hx => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have := abs_le.mp (hb p x hx); have : 2 * neckRadiusFactor ≤ 1 := by norm_num [neckRadiusFactor]
      rw [abs_le]; constructor <;> nlinarith)
  convert h using 2 with p x
  simp; ring

variable [Fact ProfileFunctionProperties]

lemma isSmoothNear_regularizedLogSincProfile {y : ℝ} (hy : y ∈ Icc (-3 / 4 : ℝ) (3 / 4)) : IsSmoothNear regularizedLogSincProfile y :=
  (Fact.out : ProfileFunctionProperties).regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma hasUniformDerivBounds_log_and_regularizedLogSincProfile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (S : Set E) (hS1 : ∀ x ∈ S, |ℓ x| ≤ 1) :
    HasUniformDerivBounds k (fun _ : CuspParameter => S) 1 (fun p x => Real.log (1 - 2 * p.1.1 * neckRadiusFactor * ℓ x)) ∧
    HasUniformDerivBounds k (fun _ : CuspParameter => S) 1 (fun p x => regularizedLogSincProfile (p.1.2.1 * (1 - 2 * p.1.1 * neckRadiusFactor * ℓ x))) := by
  obtain ⟨h1, hv⟩ := hasUniformDerivBounds_one_sub_mul_clm k ℓ hℓ S hS1
  have hr : 2 * neckRadiusFactor = 1 / 200 := by norm_num [neckRadiusFactor]
  refine ⟨hasUniformDerivBounds_log k _ h1 (1 / 2) (by norm_num) (fun p x hx => by linarith [(hv p x hx).1]), ?_⟩
  have h2 := hasUniformDerivBounds_smul k (fun _ : CuspParameter => S) (fun p => p.1.2.1) h1 (1 / 2) (fun p => by
    rw [abs_of_nonneg p.2.2.1]; exact p.2.2.2.1)
  have h3 := hasUniformDerivBounds_comp_of_isCompact k (fun _ : CuspParameter => S) (Icc (-3 / 4 : ℝ) (3 / 4)) regularizedLogSincProfile _ isCompact_Icc (fun y hy => isSmoothNear_regularizedLogSincProfile hy) h2
    (fun p x hx => by
      have := hv p x hx; have := p.2.2.1; have := p.2.2.2.1
      simp only [smul_eq_mul]; constructor <;> nlinarith)
  exact h3

lemma exists_bound_of_hasUniformDerivBounds {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} {S : ι → Set E} {g : ι → E → A} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, IsSmoothNear (g i) x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C := by
  obtain ⟨hs, C, hC0, hC⟩ := h
  exact ⟨C, hC0, fun i x hx => ⟨hs i x hx, fun j hj => by simpa using hC i x hx j hj⟩⟩

def realProdUnitBall : Set (ℝ × ℂ) := (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1
lemma isOpen_realProdUnitBall : IsOpen realProdUnitBall := isOpen_univ.prod isOpen_ball

def reSnd : ℝ × ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
lemma norm_reSnd_le_one : ‖reSnd‖ ≤ 1 := by
  unfold reSnd
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.reCLM_norm, one_mul]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ
lemma abs_reSnd_le_one (x : ℝ × ℂ) (hx : x ∈ realProdUnitBall) : |reSnd x| ≤ 1 := by
  have := mem_ball_zero_iff.mp hx.2
  simp only [reSnd, ContinuousLinearMap.coe_comp', Function.comp, ContinuousLinearMap.coe_snd', reCLM_apply]
  exact (abs_re_le_norm _).trans this.le

def normalizedLogDensity (A : ℝ) (p : CuspParameter) (q : ℝ × ℂ) : ℝ := (2 * Real.log (neckRadiusFactor * A) - regularizedLogSincProfile p.1.2.2) +
  (-2 : ℝ) • Real.log (1 - 2 * p.1.1 * neckRadiusFactor * q.2.re) + regularizedLogSincProfile (p.1.2.1 * (1 - 2 * p.1.1 * neckRadiusFactor * q.2.re))

lemma exists_abs_regularizedLogSincProfile_le : ∃ M, ∀ b ∈ Icc (0 : ℝ) (1 / 2), |regularizedLogSincProfile b| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    (f := regularizedLogSincProfile) (fun b hb => (isSmoothNear_regularizedLogSincProfile ⟨by linarith [hb.1], by linarith [hb.2]⟩).self_of_nhds.continuousAt.continuousWithinAt)
  exact ⟨M, fun b hb => by simpa using hM b hb⟩

lemma exists_iteratedFDeriv_normalizedLogDensity_le (A : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p : CuspParameter, ∀ q ∈ realProdUnitBall, IsSmoothNear (normalizedLogDensity A p) q ∧
    ∀ j ≤ 15, ‖iteratedFDeriv ℝ j (normalizedLogDensity A p) q‖ ≤ C := by
  obtain ⟨h1, h2⟩ := hasUniformDerivBounds_log_and_regularizedLogSincProfile 15 reSnd norm_reSnd_le_one realProdUnitBall abs_reSnd_le_one
  obtain ⟨M, hM⟩ := exists_abs_regularizedLogSincProfile_le
  have h0 := hasUniformDerivBounds_const 15 (fun _ : CuspParameter => realProdUnitBall) (fun p => 2 * Real.log (neckRadiusFactor * A) - regularizedLogSincProfile p.1.2.2)
    (|2 * Real.log (neckRadiusFactor * A)| + M) (fun p => by
      rw [Real.norm_eq_abs]; have := hM _ ⟨p.2.2.2.2.1, p.2.2.2.2.2⟩
      have := abs_sub (2 * Real.log (neckRadiusFactor * A)) (regularizedLogSincProfile p.1.2.2); linarith)
  have h1' := hasUniformDerivBounds_smul 15 (fun _ : CuspParameter => realProdUnitBall) (fun _ => (-2 : ℝ)) h1 2 (fun _ => by norm_num)
  have h := hasUniformDerivBounds_add 15 _ (hasUniformDerivBounds_add 15 _ h0 h1') h2
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasUniformDerivBounds h
  refine ⟨C, hC0, fun p q hq => ?_⟩
  have e : normalizedLogDensity A p = fun x => 2 * Real.log (neckRadiusFactor * A) - regularizedLogSincProfile p.1.2.2 + (-2 : ℝ) • Real.log (1 - 2 * p.1.1 * neckRadiusFactor * reSnd x) +
      regularizedLogSincProfile (p.1.2.1 * (1 - 2 * p.1.1 * neckRadiusFactor * reSnd x)) := by
    funext x; simp [normalizedLogDensity, reSnd]
  rw [e]; exact hC p q hq

lemma exists_iteratedFDeriv_log_one_sub_re_le : ∃ C, 0 ≤ C ∧ ∀ p : CuspParameter, ∀ ξ ∈ ball (0 : ℂ) 1,
    IsSmoothNear (fun ξ : ℂ => Real.log (1 - 2 * p.1.1 * neckRadiusFactor * ξ.re)) ξ ∧
    ∀ j ≤ 15, ‖iteratedFDeriv ℝ j (fun ξ : ℂ => Real.log (1 - 2 * p.1.1 * neckRadiusFactor * ξ.re)) ξ‖ ≤ C := by
  obtain ⟨h1, -⟩ := hasUniformDerivBounds_log_and_regularizedLogSincProfile 15 reCLM (by rw [Complex.reCLM_norm]) (ball (0 : ℂ) 1)
    (fun x hx => (abs_re_le_norm _).trans (mem_ball_zero_iff.mp hx).le)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasUniformDerivBounds h1
  exact ⟨C, hC0, fun p ξ hξ => by simpa using hC p ξ hξ⟩

lemma exists_iteratedFDeriv_snd_le : ∃ C, 0 ≤ C ∧ ∀ q ∈ realProdUnitBall, IsSmoothNear (fun q : ℝ × ℂ => q.2) q ∧
    ∀ j ≤ 15, ‖iteratedFDeriv ℝ j (fun q : ℝ × ℂ => q.2) q‖ ≤ C := by
  have h := hasUniformDerivBounds_const_add_clm 15 (fun _ : Unit => realProdUnitBall) (fun _ => (0 : ℂ)) (fun _ => ContinuousLinearMap.snd ℝ ℝ ℂ) 1
    (fun _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)
    (fun _ x hx => by simpa using (mem_ball_zero_iff.mp hx.2).le)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasUniformDerivBounds h
  exact ⟨C, hC0, fun q hq => by simpa using hC () q hq⟩

lemma jetBoundedOn_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : ℝ) (hC : 0 ≤ C) (S : Set (ℝ × ℂ)) :
    JetBoundedOn 15 C S (fun _ : ℝ × ℂ => (0 : A)) := fun x _ =>
  ⟨Filter.Eventually.of_forall fun _ => contDiffAt_const, fun j _ => by
    rw [iteratedFDeriv_zero_fun]; simpa using hC⟩

end MonopoleEquations.CuspCharts
