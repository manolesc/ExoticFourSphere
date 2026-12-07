import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by
    show f a x * g a x = f b (𝒜.transition a b x) * g b (𝒜.transition a b x)
    rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by
    show f a x + g a x = f b (𝒜.transition a b x) + g b (𝒜.transition a b x)
    rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_neg {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous (fun a x => -f a x) :=
  ⟨fun a b x hx => by
    show -f a x = -f b (𝒜.transition a b x)
    rw [hf.1 a b x hx], fun a => (hf.2 a).neg⟩

theorem isContinuous_pow {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (n : ℕ) : 𝒜.IsContinuous (fun a x => f a x ^ n) :=
  ⟨fun a b x hx => by
    show f a x ^ n = f b (𝒜.transition a b x) ^ n
    rw [hf.1 a b x hx], fun a => (hf.2 a).pow n⟩

end

section
theorem le_mul_add_div_of_sq_le_mul {x P Q δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hδ : 0 < δ) (h : x ^ 2 ≤ P * Q) :
    x ≤ δ * Q + P / (4 * δ) := by
  have h1 : P * Q ≤ (δ * Q + P / (4 * δ)) ^ 2 := by
    have e : (δ * Q + P / (4 * δ)) ^ 2 = (δ * Q - P / (4 * δ)) ^ 2 + P * Q := by
      field_simp; ring
    rw [e]; nlinarith [sq_nonneg (δ * Q - P / (4 * δ))]
  have h2 : 0 ≤ δ * Q + P / (4 * δ) := by positivity
  nlinarith [abs_le_of_sq_le_sq' (h.trans h1) h2, sq_nonneg x]

theorem abs_le_mul_add_div_of_sq_le_mul {x P Q δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hδ : 0 < δ) (h : x ^ 2 ≤ P * Q) :
    |x| ≤ δ * Q + P / (4 * δ) := by
  rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact le_mul_add_div_of_sq_le_mul hP hQ hδ h
  · exact le_mul_add_div_of_sq_le_mul hP hQ hδ (by rwa [neg_sq])
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

@[simp] theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
@[simp] theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem orthogonalSumMk_zero : (orthogonalSumMk (0 : W) (0 : W')) = 0 := rfl

theorem norm_sq_orthogonalSum_eq (p : OrthogonalSum W W') : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]

theorem inner_orthogonalSum_eq (p q : OrthogonalSum W W') : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := by
  rw [WithLp.prod_inner_apply]; rfl

theorem norm_orthogonalSumMk_left (u : W) : ‖orthogonalSumMk u (0 : W')‖ = ‖u‖ := by
  have := norm_sq_orthogonalSum_eq (orthogonalSumMk u (0 : W'))
  simp only [orthogonalSumMk_fst, orthogonalSumMk_snd, norm_zero] at this
  nlinarith [norm_nonneg (orthogonalSumMk u (0 : W')), norm_nonneg u, sq_nonneg (‖orthogonalSumMk u (0 : W')‖ - ‖u‖),
    sq_nonneg (‖orthogonalSumMk u (0 : W')‖ + ‖u‖)]

theorem norm_orthogonalSumMk_right (v : W') : ‖orthogonalSumMk (0 : W) v‖ = ‖v‖ := by
  have := norm_sq_orthogonalSum_eq (orthogonalSumMk (0 : W) v)
  simp only [orthogonalSumMk_fst, orthogonalSumMk_snd, norm_zero] at this
  nlinarith [norm_nonneg (orthogonalSumMk (0 : W) v), norm_nonneg v, sq_nonneg (‖orthogonalSumMk (0 : W) v‖ - ‖v‖),
    sq_nonneg (‖orthogonalSumMk (0 : W) v‖ + ‖v‖)]

theorem norm_fst_le_norm_pair (p : OrthogonalSum W W') : ‖p.fst‖ ≤ ‖p‖ := by
  have := norm_sq_orthogonalSum_eq p
  nlinarith [norm_nonneg p, norm_nonneg p.fst, sq_nonneg ‖p.snd‖]

theorem norm_snd_le_norm_pair (p : OrthogonalSum W W') : ‖p.snd‖ ≤ ‖p‖ := by
  have := norm_sq_orthogonalSum_eq p
  nlinarith [norm_nonneg p, norm_nonneg p.snd, sq_nonneg ‖p.fst‖]
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem firstOrderOperator_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (fun _ => (0 : W)) x = 0 := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
end

end CokernelEstimates
end MonopoleEquations
