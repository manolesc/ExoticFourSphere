import Mathlib
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportIntegralEquation

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open Classical in
def curryOnUnitInterval {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ × P → W) (p : P) :
    C(unitInterval, W) :=
  if h : Continuous (fun σ : unitInterval => f (σ.1, p)) then ⟨_, h⟩ else 0

theorem curryOnUnitInterval_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × P → W}
    {V : Set P} (hf : ContinuousOn f (univ ×ˢ V)) {p : P} (hp : p ∈ V) (σ : unitInterval) :
    curryOnUnitInterval f p σ = f (σ.1, p) := by
  have h : Continuous (fun σ : unitInterval => f (σ.1, p)) :=
    hf.comp_continuous (by fun_prop) (fun σ => ⟨mem_univ _, hp⟩)
  rw [curryOnUnitInterval, dif_pos h]; rfl

def continuousMapApplyCLM (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    C(unitInterval, P →L[ℝ] W) →L[ℝ] P →L[ℝ] C(unitInterval, W) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (φ : C(unitInterval, P →L[ℝ] W)) (h : P) =>
      (⟨fun σ => φ σ h, (ContinuousLinearMap.apply ℝ W h).continuous.comp φ.continuous⟩ :
        C(unitInterval, W)))
      (fun _ _ _ => ContinuousMap.ext fun _ => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, map_smul,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply] <;> rfl)
      (fun _ _ _ => ContinuousMap.ext fun _ => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, map_smul,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply] <;> rfl)
      (fun _ _ _ => ContinuousMap.ext fun _ => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, map_smul,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply] <;> rfl)
      (fun _ _ _ => ContinuousMap.ext fun _ => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, map_smul,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply] <;> rfl)) 1
    (fun φ h => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro σ
      simp only [LinearMap.mk₂_apply, one_mul]
      exact (φ σ).le_of_opNorm_le (φ.norm_coe_le_norm σ) h)

@[simp] theorem continuousMapApplyCLM_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : C(unitInterval, P →L[ℝ] W)) (h : P) (σ : unitInterval) : continuousMapApplyCLM W φ h σ = φ σ h := by simp [continuousMapApplyCLM] <;> rfl

def partialDerivSnd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ × P → W) (z : ℝ × P) :
    P →L[ℝ] W := fderiv ℝ f z ∘L ContinuousLinearMap.inr ℝ ℝ P

theorem continuousOn_partialDerivSnd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × P → W} {V : Set P}
    (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f (univ ×ˢ V)) : ContinuousOn (partialDerivSnd f) (univ ×ˢ V) :=
  ((ContinuousLinearMap.inr ℝ ℝ P).precomp W).continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hV) le_rfl)

theorem hasFDerivAt_partialDerivSnd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × P → W}
    {V : Set P} (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f (univ ×ˢ V)) (σ : ℝ) {q : P} (hq : q ∈ V) :
    HasFDerivAt (fun y => f (σ, y)) (partialDerivSnd f (σ, q)) q := by
  have h1 : DifferentiableAt ℝ f (σ, q) :=
    (hf.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hq⟩)
  exact h1.hasFDerivAt.comp q (hasFDerivAt_prodMk_right σ q)

theorem hasFDerivAt_curryOnUnitInterval [ProperSpace P] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × P → W} {V : Set P} (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f (univ ×ˢ V)) {p : P}
    (hp : p ∈ V) : HasFDerivAt (curryOnUnitInterval f) (continuousMapApplyCLM W (curryOnUnitInterval (partialDerivSnd f) p)) p := by
  have hc : ContinuousOn f (univ ×ˢ V) := hf.continuousOn
  have hc' := continuousOn_partialDerivSnd hV hf
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ0, hδ0, hb⟩ := Metric.isOpen_iff.mp hV p hp
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall p (δ0 / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall p _)
  have hKV : Icc (0 : ℝ) 1 ×ˢ closedBall p (δ0 / 2) ⊆ univ ×ˢ V := fun z hz =>
    ⟨mem_univ _, hb (closedBall_subset_ball (by linarith) hz.2)⟩
  obtain ⟨δ1, hδ1, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hc'.mono hKV)) ε hε
  have hδ : 0 < min (δ0 / 2) δ1 := lt_min (by linarith) hδ1
  filter_upwards [ball_mem_nhds (0 : P) hδ] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  have hsub : ball p (min (δ0 / 2) δ1) ⊆ V := fun y hy =>
    hb (ball_subset_ball (by have := min_le_left (δ0 / 2) δ1; linarith) hy)
  have hph : p + h ∈ ball p (min (δ0 / 2) δ1) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_min hh.1 hh.2
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  have e1 : (curryOnUnitInterval f (p + h) - curryOnUnitInterval f p - continuousMapApplyCLM W (curryOnUnitInterval (partialDerivSnd f) p) h) σ =
      f (σ.1, p + h) - f (σ.1, p) - partialDerivSnd f (σ.1, p) (p + h - p) := by
    simp only [ContinuousMap.sub_apply, continuousMapApplyCLM_apply, add_sub_cancel_left]
    rw [curryOnUnitInterval_apply hc (hsub hph), curryOnUnitInterval_apply hc hp, curryOnUnitInterval_apply hc' hp]
  rw [e1]
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun y => f (σ.1, y))
    (f' := fun y => partialDerivSnd f (σ.1, y)) (φ := partialDerivSnd f (σ.1, p)) (C := ε)
    (s := ball p (min (δ0 / 2) δ1))
    (fun y hy => (hasFDerivAt_partialDerivSnd hV hf σ.1 (hsub hy)).hasFDerivWithinAt)
    (fun y hy => by
      have hy' : dist y p < min (δ0 / 2) δ1 := hy
      have hσ : σ.1 ∈ Icc (0 : ℝ) 1 := σ.2
      have := hu (σ.1, y) ⟨hσ, by rw [mem_closedBall]; exact (hy'.trans_le (min_le_left _ _)).le⟩
        (σ.1, p) ⟨hσ, mem_closedBall_self (by linarith)⟩
        (by rw [Prod.dist_eq, dist_self]; simpa using hy'.trans_le (min_le_right _ _))
      rw [← dist_eq_norm]; exact this.le)
    (convex_ball p _) (mem_ball_self hδ) hph
  simpa using key

theorem contDiffOn_nat_curryOnUnitInterval [ProperSpace P] (n : ℕ) : ∀ (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : ℝ × P → W) (V : Set P), IsOpen V → ContDiffOn ℝ ∞ f (univ ×ˢ V) →
    ContDiffOn ℝ n (curryOnUnitInterval f) V := by
  induction n with
  | zero =>
    intro W _ _ f V hV hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hasFDerivAt_curryOnUnitInterval hV (hf.of_le (by simp)) hp).continuousAt.continuousWithinAt
  | succ n ih =>
    intro W _ _ f V hV hf
    have hf1 : ContDiffOn ℝ 1 f (univ ×ˢ V) := hf.of_le (by simp)
    have hd : ∀ p ∈ V, HasFDerivAt (curryOnUnitInterval f) (continuousMapApplyCLM W (curryOnUnitInterval (partialDerivSnd f) p)) p :=
      fun p hp => hasFDerivAt_curryOnUnitInterval hV hf1 hp
    have hpd : ContDiffOn ℝ ∞ (partialDerivSnd f) (univ ×ˢ V) :=
      ((ContinuousLinearMap.inr ℝ ℝ P).precomp W).contDiff.comp_contDiffOn
        (hf.fderiv_of_isOpen (isOpen_univ.prod hV) (by simp))
    have ih' := ih (P →L[ℝ] W) (partialDerivSnd f) V hV hpd
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    exact ((continuousMapApplyCLM W).contDiff.comp_contDiffOn ih').congr fun p hp => (hd p hp).fderiv

theorem contDiffOn_curryOnUnitInterval [ProperSpace P] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × P → W} {V : Set P} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ V)) :
    ContDiffOn ℝ ∞ (curryOnUnitInterval f) V :=
  contDiffOn_infty.mpr fun n => contDiffOn_nat_curryOnUnitInterval n W f V hV hf

end ParallelTransportIntegralEquation
end MonopoleEquations
