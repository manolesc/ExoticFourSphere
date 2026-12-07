import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl

variable {A Y : Type} [PseudoMetricSpace A] {W W₁ W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

def IsBoundedAndNormSubLeMulDist (U : Set A) (K : Set Y) (F : A → Y → W) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ x ∈ U, ∀ y ∈ K, ‖F x y‖ ≤ M ∧ ∀ x' ∈ U, ‖F x y - F x' y‖ ≤ L * dist x x'

namespace IsBoundedAndNormSubLeMulDist
variable {U : Set A} {K : Set Y}

theorem congr_of_eqOn {f g : A → Y → W} (hf : IsBoundedAndNormSubLeMulDist U K f) (h : ∀ x ∈ U, ∀ y ∈ K, f x y = g x y) : IsBoundedAndNormSubLeMulDist U K g := by
  obtain ⟨M, L, hM, hL, hf⟩ := hf
  refine ⟨M, L, hM, hL, fun x hx y hy => ⟨?_, fun x' hx' => ?_⟩⟩
  · rw [← h x hx y hy]; exact (hf x hx y hy).1
  · rw [← h x hx y hy, ← h x' hx' y hy]; exact (hf x hx y hy).2 x' hx'

theorem const (c : Y → W) (M : ℝ) (h : ∀ y ∈ K, ‖c y‖ ≤ M) : IsBoundedAndNormSubLeMulDist U K (fun _ y => c y) :=
  ⟨max M 0, 0, le_max_right _ _, le_rfl, fun _ _ y hy =>
    ⟨(h y hy).trans (le_max_left _ _), fun x' _ => by simp⟩⟩

theorem add {f g : A → Y → W} (hf : IsBoundedAndNormSubLeMulDist U K f) (hg : IsBoundedAndNormSubLeMulDist U K g) : IsBoundedAndNormSubLeMulDist U K (fun x y => f x y + g x y) := by
  obtain ⟨M, L, hM, hL, h⟩ := hf
  obtain ⟨M', L', hM', hL', h'⟩ := hg
  refine ⟨M + M', L + L', by positivity, by positivity, fun x hx y hy => ⟨?_, fun x' hx' => ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (h x hx y hy).1 (h' x hx y hy).1)
  · have : f x y + g x y - (f x' y + g x' y) = (f x y - f x' y) + (g x y - g x' y) := by abel
    rw [this, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h x hx y hy).2 x' hx') ((h' x hx y hy).2 x' hx'))

theorem continuousLinearMap_comp (T : W₁ →L[ℝ] W) {f : A → Y → W₁} (hf : IsBoundedAndNormSubLeMulDist U K f) : IsBoundedAndNormSubLeMulDist U K (fun x y => T (f x y)) := by
  obtain ⟨M, L, hM, hL, h⟩ := hf
  refine ⟨‖T‖ * M, ‖T‖ * L, by positivity, by positivity, fun x hx y hy => ⟨?_, fun x' hx' => ?_⟩⟩
  · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x hx y hy).1 (norm_nonneg _))
  · rw [← map_sub, mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h x hx y hy).2 x' hx') (norm_nonneg _))

theorem sum {ι : Type} (s : Finset ι) {f : ι → A → Y → W} (h : ∀ i ∈ s, IsBoundedAndNormSubLeMulDist U K (f i)) :
    IsBoundedAndNormSubLeMulDist U K (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const (U := U) (K := K) (fun _ => (0 : W)) 0 (by simp)).congr_of_eqOn fun _ _ _ _ => by simp
  | insert a s ha ih =>
    refine (add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr_of_eqOn
      fun x _ y _ => ?_
    rw [Finset.sum_insert ha]

theorem bilinear (B : W₁ →L[ℝ] W₂ →L[ℝ] W) {f : A → Y → W₁} {g : A → Y → W₂} (hf : IsBoundedAndNormSubLeMulDist U K f)
    (hg : IsBoundedAndNormSubLeMulDist U K g) : IsBoundedAndNormSubLeMulDist U K (fun x y => B (f x y) (g x y)) := by
  obtain ⟨M, L, hM, hL, h⟩ := hf
  obtain ⟨M', L', hM', hL', h'⟩ := hg
  refine ⟨‖B‖ * M * M', ‖B‖ * (L * M' + M * L'), by positivity, by positivity,
    fun x hx y hy => ⟨?_, fun x' hx' => ?_⟩⟩
  · calc ‖B (f x y) (g x y)‖ ≤ ‖B‖ * ‖f x y‖ * ‖g x y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M * M' := by gcongr; exacts [(h x hx y hy).1, (h' x hx y hy).1]
  · have e : B (f x y) (g x y) - B (f x' y) (g x' y) =
        B (f x y - f x' y) (g x y) + B (f x' y) (g x y - g x' y) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [e]
    have h1 := (h x hx y hy).2 x' hx'
    have h2 := (h' x hx y hy).2 x' hx'
    have h3 := (h x' hx' y hy).1
    have h4 := (h' x hx y hy).1
    have hd := dist_nonneg (x := x) (y := x')
    calc _ ≤ ‖B (f x y - f x' y) (g x y)‖ + ‖B (f x' y) (g x y - g x' y)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f x y - f x' y‖ * ‖g x y‖ + ‖B‖ * ‖f x' y‖ * ‖g x y - g x' y‖ :=
          add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * (L * dist x x') * M' + ‖B‖ * M * (L' * dist x x') := by gcongr
      _ = ‖B‖ * (L * M' + M * L') * dist x x' := by ring

theorem apply {f : A → Y → (W₁ →L[ℝ] W)} {g : A → Y → W₁} (hf : IsBoundedAndNormSubLeMulDist U K f) (hg : IsBoundedAndNormSubLeMulDist U K g) :
    IsBoundedAndNormSubLeMulDist U K (fun x y => f x y (g x y)) :=
  bilinear (ContinuousLinearMap.id ℝ (W₁ →L[ℝ] W)) hf hg

theorem mul {f g : A → Y → ℝ} (hf : IsBoundedAndNormSubLeMulDist U K f) (hg : IsBoundedAndNormSubLeMulDist U K g) : IsBoundedAndNormSubLeMulDist U K (fun x y => f x y * g x y) :=
  bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : A → Y → V} (hf : IsBoundedAndNormSubLeMulDist U K f)
    (hg : IsBoundedAndNormSubLeMulDist U K g) : IsBoundedAndNormSubLeMulDist U K (fun x y => ⟪f x y, g x y⟫) :=
  bilinear (innerSL ℝ) hf hg

theorem of_dist_le_mul_dist {D : Set A} {f : A → W} {C : NNReal} (hf : LipschitzOnWith C f D) {x₀ : A} (hx₀ : x₀ ∈ D) :
    IsBoundedAndNormSubLeMulDist (D ∩ ball x₀ 1) K (fun x _ => f x) := by
  refine ⟨‖f x₀‖ + C, C, by positivity, C.2, fun x hx y _ => ⟨?_, fun x' hx' => ?_⟩⟩
  · have h1 := hf.dist_le_mul x hx.1 x₀ hx₀
    have h2 : dist x x₀ < 1 := hx.2
    rw [dist_eq_norm] at h1
    calc ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by congr 1; abel
      _ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_add_le _ _
      _ ≤ ‖f x₀‖ + C := by
          gcongr; exact h1.trans (mul_le_of_le_one_right C.2 h2.le)
  · have := hf.dist_le_mul x hx.1 x' hx'.1
    rwa [dist_eq_norm] at this

end IsBoundedAndNormSubLeMulDist
end MonopoleEquations.SectionCoordsDistControl
