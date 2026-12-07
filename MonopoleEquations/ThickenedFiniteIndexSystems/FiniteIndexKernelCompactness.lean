import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSliceExistence

theorem exists_norm_le_apply_add_finiteRank_of_isFiniteIndex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fact FiniteIndexParametrixCriterion]
    (T : E →L[ℝ] F) (hT : IsFiniteIndex T) :
    ∃ (c : ℝ) (P : E →L[ℝ] E), 0 < c ∧ IsFiniteRank P ∧ ∀ h, ‖h‖ ≤ c * (‖T h‖ + ‖P h‖) := by
  obtain ⟨S, hS, -, -⟩ := ((Fact.out : FiniteIndexParametrixCriterion) E F T).1 hT
  refine ⟨‖S‖ + 1, 1 - S ∘L T, by positivity, ?_, fun h => ?_⟩
  · unfold IsFiniteRank at *
    have hle : ((1 : E →L[ℝ] E) - S ∘L T).range ≤ (S ∘L T - (1 : E →L[ℝ] E)).range := by
      rintro _ ⟨v, rfl⟩
      refine ⟨-v, ?_⟩
      simp; abel
    exact Submodule.finiteDimensional_of_le hle
  · have h1 : h = S (T h) + (1 - S ∘L T) h := by simp
    have h2 : ‖h‖ ≤ ‖S‖ * ‖T h‖ + ‖(1 - S ∘L T) h‖ := by
      calc ‖h‖ = ‖S (T h) + (1 - S ∘L T) h‖ := by rw [← h1]
        _ ≤ ‖S (T h)‖ + ‖(1 - S ∘L T) h‖ := norm_add_le _ _
        _ ≤ ‖S‖ * ‖T h‖ + ‖(1 - S ∘L T) h‖ := by gcongr; exact S.le_opNorm _
    have := norm_nonneg (T h); have := norm_nonneg ((1 - S ∘L T) h); have := norm_nonneg S
    nlinarith

section
variable {X Y L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

theorem exists_norm_sub_le_on_kernel_of_isFiniteIndex [Fact FiniteIndexParametrixCriterion] (f : ℝ × X → Y) (z₀ : ℝ × X) (D : ℝ × X →L[ℝ] Y)
    (hD : HasStrictFDerivAt f D z₀) (A : X →L[ℝ] Y) (hA : ∀ h, A h = D (0, h)) (δ₀ : X →L[ℝ] L')
    (hT : IsFiniteIndex (A.prod δ₀)) : ∃ ρ > 0, ∃ (M : ℝ) (P : X →L[ℝ] X), 0 ≤ M ∧ IsFiniteRank P ∧
      ∀ z w : ℝ × X, z ∈ Metric.closedBall z₀ ρ → w ∈ Metric.closedBall z₀ ρ →
        δ₀ (z.2 - w.2) = 0 →
        ‖z.2 - w.2‖ ≤ M * (‖f z - f w‖ + |z.1 - w.1| + ‖P (z.2 - w.2)‖) := by
  obtain ⟨c, P, hc, hP, hest⟩ := exists_norm_le_apply_add_finiteRank_of_isFiniteIndex (A.prod δ₀) hT
  set e : ℝ := 1 / (2 * c) with he_def
  have hε : (0:ℝ) < e := by positivity
  have hce : c * e = 1 / 2 := by rw [he_def]; field_simp
  have hev := hD.isLittleO.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r / 2, by positivity, 2 * c * ‖D‖ + 2 * c + 1, P, by positivity, hP, ?_⟩
  intro z w hz hw hδ
  have hzw : dist (z, w) (z₀, z₀) < r := by
    rw [Prod.dist_eq]
    rw [Metric.mem_closedBall] at hz hw
    exact max_lt (by simp only; linarith) (by simp only; linarith)
  have key := hball hzw
  simp only at key
  set h := z.2 - w.2 with hh
  set s := z.1 - w.1 with hs
  have hsub : z - w = (s, h) := rfl
  have hDsplit : D (z - w) = D (s, 0) + A h := by
    rw [hA, hsub, ← map_add]; simp
  have h1 := hest h
  have hTh : ‖(A.prod δ₀) h‖ = ‖A h‖ := by
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, hδ, norm_zero]
    exact max_eq_left (norm_nonneg _)
  rw [hTh] at h1
  have hs0 : ‖D (s, 0)‖ ≤ ‖D‖ * |s| := by
    calc ‖D (s, 0)‖ ≤ ‖D‖ * ‖((s, 0) : ℝ × X)‖ := D.le_opNorm _
      _ = ‖D‖ * |s| := by rw [Prod.norm_def]; simp
  have hzwn : ‖z - w‖ ≤ |s| + ‖h‖ := by
    rw [hsub, Prod.norm_def]; simp only [Real.norm_eq_abs]
    exact max_le (by linarith [norm_nonneg h]) (by linarith [abs_nonneg s])
  have h2 : ‖A h‖ ≤ ‖f z - f w‖ + ‖D‖ * |s| + e * (|s| + ‖h‖) := by
    have : A h = (f z - f w) - D (s, 0) - (f z - f w - D (z - w)) := by rw [hDsplit]; abel
    rw [this]
    have k2 : ‖f z - f w - D (z - w)‖ ≤ e * (|s| + ‖h‖) := key.trans (by gcongr)
    calc _ ≤ ‖(f z - f w) - D (s, 0)‖ + ‖f z - f w - D (z - w)‖ := norm_sub_le _ _
      _ ≤ ‖f z - f w‖ + ‖D (s, 0)‖ + ‖f z - f w - D (z - w)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have h3 : ‖h‖ ≤ c * (‖f z - f w‖ + ‖D‖ * |s| + e * (|s| + ‖h‖) + ‖P h‖) :=
    h1.trans (by gcongr)
  have e1 : c * (‖f z - f w‖ + ‖D‖ * |s| + e * (|s| + ‖h‖) + ‖P h‖) =
      c * ‖f z - f w‖ + c * ‖D‖ * |s| + (c * e) * (|s| + ‖h‖) + c * ‖P h‖ := by ring
  rw [e1, hce] at h3
  have h4 : ‖h‖ ≤ 2 * c * ‖f z - f w‖ + 2 * c * ‖D‖ * |s| + |s| + 2 * c * ‖P h‖ := by linarith
  have := norm_nonneg (f z - f w); have := norm_nonneg (P h); have := abs_nonneg s
  have := norm_nonneg D
  nlinarith [mul_nonneg (mul_nonneg hc.le (norm_nonneg D)) (norm_nonneg (f z - f w)),
    mul_nonneg (mul_nonneg hc.le (norm_nonneg D)) (norm_nonneg (P h)),
    mul_nonneg hc.le (abs_nonneg s), mul_nonneg hc.le (norm_nonneg (f z - f w)),
    mul_nonneg hc.le (norm_nonneg (P h))]

theorem exists_subseq_tendsto_on_kernel_of_isFiniteIndex [Fact FiniteIndexParametrixCriterion] (f : ℝ × X → Y) (z₀ : ℝ × X) (D : ℝ × X →L[ℝ] Y)
    (hD : HasStrictFDerivAt f D z₀) (A : X →L[ℝ] Y) (hA : ∀ h, A h = D (0, h)) (δ₀ : X →L[ℝ] L')
    (hT : IsFiniteIndex (A.prod δ₀)) : ∃ ρ > 0, ∀ (z : ℕ → ℝ × X) (y : Y),
      (∀ n, z n ∈ Metric.closedBall z₀ ρ ∧ δ₀ ((z n).2 - z₀.2) = 0) →
      Tendsto (fun n => f (z n)) atTop (𝓝 y) →
      ∃ (φ : ℕ → ℕ) (z' : ℝ × X), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z') := by
  obtain ⟨ρ, hρ, M, P, hM, hP, hest⟩ := exists_norm_sub_le_on_kernel_of_isFiniteIndex f z₀ D hD A hA δ₀ hT
  refine ⟨ρ, hρ, fun z y hz hy => ?_⟩
  have : FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) := hP
  let w : ℕ → ℝ × LinearMap.range (P : X →ₗ[ℝ] X) :=
    fun n => ((z n).1, ⟨P (z n).2, ⟨(z n).2, rfl⟩⟩)
  have hwb : ∀ n, w n ∈ Metric.closedBall (0 : ℝ × LinearMap.range (P : X →ₗ[ℝ] X))
      ((‖z₀‖ + ρ) * (‖P‖ + 1)) := by
    intro n
    have hzn : ‖z n‖ ≤ ‖z₀‖ + ρ := norm_le_of_mem_closedBall (hz n).1
    have hR : 0 ≤ ‖z₀‖ + ρ := by positivity
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · have : ‖(z n).1‖ ≤ ‖z n‖ := norm_fst_le _
      nlinarith [norm_nonneg P]
    · show ‖P (z n).2‖ ≤ _
      have : ‖(z n).2‖ ≤ ‖z n‖ := norm_snd_le _
      calc ‖P (z n).2‖ ≤ ‖P‖ * ‖(z n).2‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (‖z₀‖ + ρ) := by gcongr; linarith
        _ ≤ _ := by nlinarith [norm_nonneg P]
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hwb
  have hc1 : CauchySeq (w ∘ φ) := hlim.cauchySeq
  have hc2 : CauchySeq (fun n => f (z (φ n))) := (hy.comp hφ.tendsto_atTop).cauchySeq
  have hc : CauchySeq (z ∘ φ) := by
    rw [Metric.cauchySeq_iff] at hc1 hc2 ⊢
    intro ε hε
    set η := ε / (3 * M + 3) with hη_def
    have hη : 0 < η := by positivity
    have hηε : (3 * M + 3) * η = ε := by rw [hη_def]; field_simp
    obtain ⟨N1, hN1⟩ := hc1 η hη
    obtain ⟨N2, hN2⟩ := hc2 η hη
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have a1 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have a2 := hN2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    have e := hest (z (φ m)) (z (φ n)) (hz _).1 (hz _).1 (by
      rw [show (z (φ m)).2 - (z (φ n)).2 = ((z (φ m)).2 - z₀.2) - ((z (φ n)).2 - z₀.2) by abel,
        map_sub, (hz _).2, (hz _).2, sub_zero])
    have dt : |(z (φ m)).1 - (z (φ n)).1| ≤ dist ((w ∘ φ) m) ((w ∘ φ) n) := by
      rw [Prod.dist_eq]; exact le_trans (le_of_eq (Real.dist_eq _ _).symm) (le_max_left _ _)
    have dP : ‖P ((z (φ m)).2 - (z (φ n)).2)‖ ≤ dist ((w ∘ φ) m) ((w ∘ φ) n) := by
      rw [Prod.dist_eq]; refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [Subtype.dist_eq, dist_eq_norm, map_sub]; rfl
    have df : ‖f (z (φ m)) - f (z (φ n))‖ < η := by rw [← dist_eq_norm]; exact a2
    have dz : dist ((z ∘ φ) m) ((z ∘ φ) n) ≤
        |(z (φ m)).1 - (z (φ n)).1| + ‖(z (φ m)).2 - (z (φ n)).2‖ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_le (by simp only [Function.comp]; linarith [norm_nonneg ((z (φ m)).2 - (z (φ n)).2)])
        (by simp only [Function.comp]; linarith [abs_nonneg ((z (φ m)).1 - (z (φ n)).1)])
    have hx : ‖(z (φ m)).2 - (z (φ n)).2‖ ≤ M * (3 * η) :=
      e.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    nlinarith
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨φ, z', hφ, hz'⟩

end

end GaugeSliceExistence
end MonopoleEquations
