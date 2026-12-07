import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBounds

variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem hasUniformDerivBounds_of_weight_le [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, w i ≤ C * w' i) : HasUniformDerivBounds k S w' g := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w').2.2.1 g k S hg le_rfl
    (fun _ => subset_rfl) ⟨C, hC, fun i _ => h i⟩

theorem hasUniformDerivBounds_of_le_order [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k k' : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hk : k' ≤ k) : HasUniformDerivBounds k' S w g := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.1 g k' S hg hk
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp⟩

theorem hasUniformDerivBounds_two_singleton [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hk : 2 ≤ k) :
    HasUniformDerivBounds 2 (fun p : (Σ i, S i) => ({p.2.1} : Set E)) (fun p => w p.1) (fun p => g p.1) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  have h1 := (H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.1 g
    (Sigma.fst : (Σ i, S i) → ι) hg
  exact (H (ι := Σ i, S i) (E := E) (A := A) (B := A) (D := A) k (S ∘ Sigma.fst) (w ∘ Sigma.fst)
    (fun p => w p.1)).2.2.1 (g ∘ Sigma.fst) 2 _ h1 hk
    (fun p => Set.singleton_subset_iff.mpr p.2.2) ⟨1, zero_le_one, fun p _ => by simp⟩

theorem hasUniformDerivBounds_sub [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x - g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' hg hg').2

theorem hasUniformDerivBounds_add [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' hg hg').1

theorem hasUniformDerivBounds_neg [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w (fun i x => -g i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.1 g
    (-ContinuousLinearMap.id ℝ A) hg

theorem hasUniformDerivBounds_bilinear [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh

theorem hasUniformDerivBounds_const [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} (c : A) :
    HasUniformDerivBounds k S 1 (fun _ _ => c) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := A) (D := A) k S 1 1).1 (fun _ => c)
    ⟨‖c‖, fun i => by simp⟩ (fun i => by simp)

theorem exists_norm_le_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {g : ι → E → A} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := h.2
  refine ⟨C, hC, fun i x hx => ?_⟩
  have := hb i x hx 0 (Nat.zero_le k)
  simpa [norm_iteratedFDeriv_zero] using this

theorem injective_of_mul_norm_le_norm_apply {H : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c) (h : ∀ v, c * ‖v‖ ≤ ‖H v‖) :
    Function.Injective H := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := h v
  rw [hv, norm_zero] at h1
  have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp h2

theorem isInvertible_of_injective {H : RealFourSpace →L[ℝ] RealFourSpace} (h : Function.Injective H) : H.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (H : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, by
    ext v; simp [LinearEquiv.coe_ofInjectiveEndo]⟩

theorem norm_le_mul_norm_inverse_apply {T : RealFourSpace →L[ℝ] RealFourSpace} {c C : ℝ} (hc : 0 < c) (h : ∀ v, c * ‖v‖ ≤ ‖T v‖) (hT : ‖T‖ ≤ C)
    (y : RealFourSpace) : ‖y‖ ≤ (C + 1) * ‖T.inverse y‖ := by
  have hi := isInvertible_of_injective (injective_of_mul_norm_le_norm_apply hc h)
  have h1 : ‖y‖ ≤ ‖T‖ * ‖T.inverse y‖ := by
    conv_lhs => rw [← ContinuousLinearMap.IsInvertible.self_apply_inverse hi y]
    exact T.le_opNorm _
  nlinarith [norm_nonneg (T.inverse y), norm_nonneg T]

theorem hasUniformDerivBounds_congr {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (h : ∀ i x, g' i x = g i x) : HasUniformDerivBounds k S w g' := by
  have : g' = g := funext fun i => funext fun x => h i x
  rwa [this]

theorem inverse_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 := ContinuousLinearMap.inverse_id

section
variable {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {c : ℝ} {F F' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)}

theorem hasUniformDerivBounds_inverse [hO : Fact UniformBoundsInvLogDetInvSqrt] (hc : 0 < c) (hF : HasUniformDerivBounds k S 1 F)
    (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖F i x v‖) : HasUniformDerivBounds k S 1 (fun i x => (F i x).inverse) := by
  have H : UniformBoundsInvLogDetInvSqrt := hO.out; unfold UniformBoundsInvLogDetInvSqrt at H
  exact ((H (ι := ι) (E := E) k S 1 c F F hc hF).1 hl).1

theorem hasUniformDerivBounds_inverse_sub [hO : Fact UniformBoundsInvLogDetInvSqrt] (hc : 0 < c) (hF : HasUniformDerivBounds k S 1 F)
    (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖F i x v‖) (hF' : HasUniformDerivBounds k S 1 F')
    (hl' : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖F' i x v‖) (hd : HasUniformDerivBounds k S w (fun i x => F i x - F' i x)) :
    HasUniformDerivBounds k S w (fun i x => (F i x).inverse - (F' i x).inverse) := by
  have H : UniformBoundsInvLogDetInvSqrt := hO.out; unfold UniformBoundsInvLogDetInvSqrt at H
  exact (((H (ι := ι) (E := E) k S w c F F' hc hF).1 hl).2.2 hF' hl' hd).1

theorem hasUniformDerivBounds_inverseSqrt [hO : Fact UniformBoundsInvLogDetInvSqrt] (hc : 0 < c) (hF : HasUniformDerivBounds k S 1 F)
    (hp : ∀ i, ∀ x ∈ S i, F i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪F i x v, v⟫) :
    HasUniformDerivBounds k S 1 (fun i x => inverseSqrt (F i x)) ∧ ∃ c' > 0, ∀ i, ∀ x ∈ S i, ∀ v, c' * ‖v‖ ≤ ‖inverseSqrt (F i x) v‖ := by
  have H : UniformBoundsInvLogDetInvSqrt := hO.out; unfold UniformBoundsInvLogDetInvSqrt at H
  exact ⟨((H (ι := ι) (E := E) k S 1 c F F hc hF).2 hp).1, ((H (ι := ι) (E := E) k S 1 c F F hc hF).2 hp).2.1⟩

theorem hasUniformDerivBounds_inverseSqrt_sub [hO : Fact UniformBoundsInvLogDetInvSqrt] (hc : 0 < c) (hF : HasUniformDerivBounds k S 1 F)
    (hp : ∀ i, ∀ x ∈ S i, F i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪F i x v, v⟫) (hF' : HasUniformDerivBounds k S 1 F')
    (hp' : ∀ i, ∀ x ∈ S i, F' i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪F' i x v, v⟫)
    (hd : HasUniformDerivBounds k S w (fun i x => F i x - F' i x)) :
    HasUniformDerivBounds k S w (fun i x => inverseSqrt (F i x) - inverseSqrt (F' i x)) := by
  have H : UniformBoundsInvLogDetInvSqrt := hO.out; unfold UniformBoundsInvLogDetInvSqrt at H
  exact ((H (ι := ι) (E := E) k S w c F F' hc hF).2 hp).2.2 hF' hp' hd
end

theorem frameBoundedOn_and_hasUniformDerivBounds_log_volumeDensity [hO : Fact FrameBoundsOfUniformBounds] {k : ℕ} {S : ι → Set RealFourSpace} {e : ι → Frame} {c : ℝ} (hc : 0 < c)
    (he : HasUniformDerivBounds k S 1 e) (hl : ∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖e i x v‖) :
    (∃ C, 1 ≤ C ∧ ∀ i, FrameBoundedOn (e i) (S i) k C) ∧ HasUniformDerivBounds k S 1 (fun i x => Real.log ((e i).volumeDensity x)) := by
  have H : FrameBoundsOfUniformBounds := hO.out; unfold FrameBoundsOfUniformBounds at H
  exact ⟨((H (ι := ι) k S).1 e c hc he hl).1, ((H (ι := ι) k S).1 e c hc he hl).2.2.1⟩

end UniformDerivBounds
end MonopoleEquations
