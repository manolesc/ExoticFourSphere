import MonopoleEquations.NeckMetricEstimates.RescaledNeckMap
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace NeckRescaleDerivBounds

variable {G Gi : ℝ → ℝ}

abbrev ComparableScaleTriple (K : ℝ) : Type :=
  {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ K * p.2.1 ∧ p.2.1 ≤ K * p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 2 / 3 * p.1}

def thirdCoordCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem thirdCoordCLM_apply (t : ℝ × ℝ × ℝ) : thirdCoordCLM t = t.2.2 := rfl

theorem norm_thirdCoordCLM_le_two : ‖thirdCoordCLM‖ ≤ 2 :=
  thirdCoordCLM.opNorm_le_bound (by norm_num) fun t => by
    rw [thirdCoordCLM_apply]
    exact ((norm_snd_le t.2).trans (norm_snd_le t)).trans (by linarith [norm_nonneg t])

theorem norm_mk_triple (a b : ℝ) (t : ℝ × ℝ × ℝ) :
    ‖((a, b, t) : ℝ × ℝ × (ℝ × ℝ × ℝ))‖ = max ‖a‖ (max ‖b‖ ‖t‖) := rfl

theorem hasUniformDerivBounds_scaledNeckRescale_of_le (h : IsNeckCoordinate G Gi) (K : ℝ) (k : ℕ) (hK : 1 ≤ K) :
    HasUniformDerivBounds k (fun _ : {i : ComparableScaleTriple K // i.1.2.2 ≤ i.1.1 / (10 * K)} =>
        closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) (fun _ => 1)
      (fun i t => neckRescale G Gi (i.1.1.1 * t.1) (i.1.1.2.1 * t.2.1) (i.1.1.2.2 * t.2.2) / i.1.1.2.2) := by
  have hK0 : 0 < K := by linarith
  refine HasUniformDerivBounds.congr_eventuallyEq (HasUniformDerivBounds.affine k _ (fun _ => 1) (fun _ => (0 : ℝ)) (fun _ => thirdCoordCLM)
    ⟨2, fun i => ⟨by simpa using norm_thirdCoordCLM_le_two, fun t ht => ?_⟩⟩ (fun _ => zero_le_one)) ?_
  · rw [zero_add, thirdCoordCLM_apply, Real.norm_eq_abs, mul_one]
    obtain ⟨-, -, ⟨c1, c2⟩⟩ := coords_mem_Icc_of_mem_closedBall ht
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨⟨⟨A, A', x⟩, hA, h1, h2, hx, h3⟩, hP⟩ t ht
    dsimp only at hP h1 h2 hx h3 hA ⊢
    rw [le_div_iff₀ (by positivity)] at hP
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num : (1 / 10 : ℝ) < 1 / 5) ht)]
      with s hs
    obtain ⟨⟨s1a, s1b⟩, ⟨s2a, s2b⟩, ⟨s3a, s3b⟩⟩ := coords_mem_Ioo_of_mem_ball hs
    have hA' : 0 < A' := by nlinarith
    have q1 : 10 * x ≤ A := by nlinarith
    have q2 : 10 * x ≤ A' := by nlinarith
    have r1 : x * s.2.2 ≤ A * s.1 / 4 := by
      nlinarith [mul_lt_mul_of_pos_left s3b hx, mul_lt_mul_of_pos_left s1a hA]
    have r2 : x * s.2.2 ≤ A' * s.2.1 / 4 := by
      nlinarith [mul_lt_mul_of_pos_left s3b hx, mul_lt_mul_of_pos_left s2a hA']
    rw [neckRescale_eq_self_of_le_quarter h (mul_pos hA (by linarith)) (mul_pos hA' (by linarith)) (mul_pos hx (by linarith)) r1 r2,
      zero_add, thirdCoordCLM_apply]
    field_simp

theorem hasUniformDerivBounds_scaledNeckRescale_of_not_le [Fact UniformDerivBoundsClosedUnderComp] (h : IsNeckCoordinate G Gi) (K : ℝ) (k : ℕ) (hK : 1 ≤ K) :
    HasUniformDerivBounds k (fun _ : {i : ComparableScaleTriple K // ¬ i.1.2.2 ≤ i.1.1 / (10 * K)} =>
        closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) (fun _ => 1)
      (fun i t => neckRescale G Gi (i.1.1.1 * t.1) (i.1.1.2.1 * t.2.1) (i.1.1.2.2 * t.2.2) / i.1.1.2.2) := by
  have hK0 : 0 < K := by linarith
  let J := {i : ComparableScaleTriple K // ¬ i.1.2.2 ≤ i.1.1 / (10 * K)}
  let Lin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ × ℝ))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))
  let c : J → ℝ × ℝ × (ℝ × ℝ × ℝ) := fun i => (i.1.1.2.1 / i.1.1.1, i.1.1.2.2 / i.1.1.1, 0)
  have hLin : ∀ t, Lin t = (0, 0, t) := fun t => rfl
  have hsum : ∀ i t, c i + Lin t = (i.1.1.2.1 / i.1.1.1, i.1.1.2.2 / i.1.1.1, t) := by
    intro i t; rw [hLin]; simp [c]
  let Kset : Set (ℝ × ℝ × (ℝ × ℝ × ℝ)) :=
    Icc (1 / K) K ×ˢ (Icc (1 / (10 * K)) (2 / 3) ×ˢ closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10))
  have hKc : IsCompact Kset := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hab : ∀ i : J, i.1.1.2.1 / i.1.1.1 ∈ Icc (1 / K) K ∧
      i.1.1.2.2 / i.1.1.1 ∈ Icc (1 / (10 * K)) (2 / 3) := by
    rintro ⟨⟨⟨A, A', x⟩, hA, h1, h2, hx, h3⟩, hP⟩
    dsimp only at hP h1 h2 hx h3 hA ⊢
    push Not at hP
    rw [div_lt_iff₀ (by positivity)] at hP
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_le_div_iff₀ hK0 hA]; nlinarith
    · rw [div_le_iff₀ hA]; linarith
    · rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
    · rw [div_le_iff₀ hA]; linarith
  have hmaps : ∀ i : J, MapsTo (fun t => c i + Lin t)
      (closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) Kset := by
    intro i t ht
    simp only [hsum]
    exact ⟨(hab i).1, (hab i).2, ht⟩
  have hKV : ∀ y ∈ Kset, y ∈ rescaledMapDomain := by
    rintro ⟨α, β, t⟩ ⟨_, hβ, ht⟩
    obtain ⟨⟨a1, _⟩, -, ⟨c1, c2⟩⟩ := coords_mem_Icc_of_mem_closedBall ht
    have hb0 : 0 < 1 / (10 * K) := by positivity
    have hb : 0 < β := hb0.trans_le hβ.1
    refine ⟨hb, by linarith, by linarith, ?_⟩
    dsimp only
    nlinarith [hβ.2, mul_le_mul_of_nonneg_left c2 hb.le]
  have hh : HasUniformDerivBounds k (fun _ : J => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1 (fun i t => c i + Lin t) := by
    refine HasUniformDerivBounds.affine k _ 1 c (fun _ => Lin) ⟨K + 2, fun i => ⟨?_, fun t ht => ?_⟩⟩ (fun _ => zero_le_one)
    · show ‖Lin‖ ≤ (K + 2) * 1
      rw [mul_one]
      refine Lin.opNorm_le_bound (by linarith) fun t => ?_
      rw [hLin, norm_mk_triple, norm_zero, max_eq_right (norm_nonneg t), max_eq_right (norm_nonneg t)]
      nlinarith [norm_nonneg t]
    · show ‖c i + Lin t‖ ≤ (K + 2) * 1
      rw [mul_one, hsum, norm_mk_triple]
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hab i
      have ha0 : 0 < 1 / K := by positivity
      have hb0 : 0 < 1 / (10 * K) := by positivity
      refine max_le ?_ (max_le ?_ ((norm_le_two_of_mem_closedBall ht).trans (by linarith)))
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have key : ∀ g : J → ℝ × ℝ × ℝ → ℝ × ℝ × (ℝ × ℝ × ℝ),
      HasUniformDerivBounds k (fun _ : J => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1 g →
      (∀ i, MapsTo (g i) (closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) Kset) →
      HasUniformDerivBounds k (fun _ : J => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1 (fun i => rescaledMap G Gi ∘ g i) :=
    fun g hg hm => (((Fact.out (p := UniformDerivBoundsClosedUnderComp)) k (fun _ : J => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10))
      (1 : J → ℝ)).2.1 Kset (rescaledMap G Gi) g g hKc (fun y hy => isSmoothNear_rescaledMap h (hKV y hy)) hg hm).1
  have hcomp := key _ hh hmaps
  refine HasUniformDerivBounds.congr_eventuallyEq hcomp ?_
  rintro ⟨⟨⟨A, A', x⟩, hA, h1, h2, hx, h3⟩, hP⟩ t _
  refine Filter.Eventually.of_forall (fun s => ?_)
  show neckRescale G Gi (A * s.1) (A' * s.2.1) (x * s.2.2) / x = rescaledMap G Gi (c _ + Lin s)
  rw [hsum]
  dsimp only
  have e1 : A' / A * s.2.1 / s.1 = A' * s.2.1 / (A * s.1) := by ring
  have e2 : x / A * s.2.2 / s.1 = x * s.2.2 / (A * s.1) := by ring
  have e3 : A' / A * s.2.1 / (x / A) = A' * s.2.1 / x := by field_simp
  simp only [rescaledMap, neckRescale_apply]
  rw [e1, e2, e3]
  ring

theorem hasUniformDerivBounds_scaledNeckRescale [Fact UniformDerivBoundsClosedUnderComp] (h : IsNeckCoordinate G Gi) (K : ℝ) (k : ℕ) (hK : 1 ≤ K) :
    HasUniformDerivBounds k (fun _ : {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ K * p.2.1 ∧ p.2.1 ≤ K * p.1 ∧ 0 < p.2.2 ∧
        p.2.2 ≤ 2 / 3 * p.1} => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1
      (fun p t => neckRescale G Gi (p.1.1 * t.1) (p.1.2.1 * t.2.1) (p.1.2.2 * t.2.2) / p.1.2.2) :=
  HasUniformDerivBounds.of_subtype_of_subtype_not (fun i : ComparableScaleTriple K => i.1.2.2 ≤ i.1.1 / (10 * K)) (fun _ => zero_le_one)
    (hasUniformDerivBounds_scaledNeckRescale_of_le h K k hK) (hasUniformDerivBounds_scaledNeckRescale_of_not_le h K k hK)

end NeckRescaleDerivBounds
end MonopoleEquations
