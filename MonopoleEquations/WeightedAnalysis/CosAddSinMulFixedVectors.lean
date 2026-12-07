import MonopoleEquations.WeightedAnalysis.ExponentialProductFixedVectors
noncomputable section
namespace MonopoleEquations
namespace ExponentialProductFixedVectors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cosAddSinMul (θ : ℝ) (C : E →L[ℝ] E) : E →L[ℝ] E := Real.cos θ • 1 + Real.sin θ • C

theorem cosAddSinMul_apply (θ : ℝ) (C : E →L[ℝ] E) (x : E) : cosAddSinMul θ C x = Real.cos θ • x + Real.sin θ • C x := rfl

theorem commute_cosAddSinMul {C D : E →L[ℝ] E} (h : Commute C D) (θ : ℝ) : Commute (cosAddSinMul θ C) D :=
  ((Commute.one_left D).smul_left _).add_left (h.smul_left _)

theorem eq_zero_of_cosAddSinMul_apply_eq_self (C : E →L[ℝ] E) (v : E) (hv : C (C v) = -v) (θ : ℝ) (h : cosAddSinMul θ C v = v)
    (hθ : Real.cos θ ≠ 1) : v = 0 := by
  rw [cosAddSinMul_apply] at h
  have h2 : C (Real.cos θ • v + Real.sin θ • C v) = C v := by rw [h]
  rw [map_add, map_smul, map_smul, hv] at h2
  have key : (Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2) • v = 0 := by
    have e1 : Real.sin θ • C v = (1 - Real.cos θ) • v := by
      linear_combination (norm := module) h
    have e2 : (Real.cos θ - 1) • C v = Real.sin θ • v := by
      linear_combination (norm := module) h2
    calc (Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2) • v
        = Real.sin θ • (Real.sin θ • v) + (1 - Real.cos θ) • ((1 - Real.cos θ) • v) := by
          rw [add_smul, smul_smul, smul_smul, sq, sq]
      _ = Real.sin θ • ((Real.cos θ - 1) • C v) + (1 - Real.cos θ) • (Real.sin θ • C v) := by
          rw [e1, e2]
      _ = 0 := by rw [smul_smul, smul_smul, ← add_smul]; ring_nf; simp
  have hne : Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2 ≠ 0 := by
    have := Real.sin_sq_add_cos_sq θ
    intro h0
    apply hθ
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (1 - Real.cos θ)]
  exact (smul_eq_zero.mp key).resolve_left hne

theorem cosAddSinMul_apply_cosAddSinMul_apply (C₁ C₂ : E →L[ℝ] E) (u : E) (hq : C₁ (C₁ u) = -u) (δ : ℝ) (hδ : δ = 1 ∨ δ = -1)
    (hC : C₂ u = δ • C₁ u) (θ₁ θ₂ : ℝ) : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ u) = cosAddSinMul (θ₁ + δ * θ₂) C₁ u := by
  simp only [cosAddSinMul_apply, hC, map_add, map_smul, hq]
  rcases hδ with rfl | rfl
  · simp only [one_mul, one_smul, Real.cos_add, Real.sin_add]; module
  · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg, neg_smul, one_smul, Real.cos_add,
      Real.sin_add]; module

theorem cosAddSinMul_add_apply_eq_self (C₁ C₂ : E →L[ℝ] E) (u : E) (hq : C₁ (C₁ u) = -u) (δ : ℝ) (hδ : δ = 1 ∨ δ = -1)
    (hC : C₂ u = δ • C₁ u) (θ₁ θ₂ : ℝ) (h : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ u) = u) :
    cosAddSinMul (θ₁ + δ * θ₂) C₁ u = u := by
  rw [← cosAddSinMul_apply_cosAddSinMul_apply C₁ C₂ u hq δ hδ hC θ₁ θ₂, h]

theorem add_smul_apply_apply_mem_and_eq_neg_smul (C₁ C₂ : E →L[ℝ] E) (hc : Commute C₁ C₂) (S : Submodule ℝ E)
    (hS₁ : ∀ x ∈ S, C₁ x ∈ S) (hS₂ : ∀ x ∈ S, C₂ x ∈ S)
    (hq₁ : ∀ x ∈ S, C₁ (C₁ x) = -x) (hq₂ : ∀ x ∈ S, C₂ (C₂ x) = -x)
    (v : E) (hv : v ∈ S) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    v + ε • C₁ (C₂ v) ∈ S ∧ C₂ (v + ε • C₁ (C₂ v)) = (-ε) • C₁ (v + ε • C₁ (C₂ v)) := by
  have huS : v + ε • C₁ (C₂ v) ∈ S := S.add_mem hv (S.smul_mem _ (hS₁ _ (hS₂ _ hv)))
  refine ⟨huS, ?_⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hC12 : C₁ (C₂ (C₁ (C₂ v))) = v := by
    have : C₂ (C₁ (C₂ v)) = C₁ (C₂ (C₂ v)) := by
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply C₁, hc.eq.symm]
    rw [this, hq₂ v hv, map_neg, map_neg, hq₁ v hv, neg_neg]
  have e1 : C₁ (C₂ (v + ε • C₁ (C₂ v))) = ε • (v + ε • C₁ (C₂ v)) := by
    rw [map_add, map_add, map_smul, map_smul, hC12, smul_add, smul_smul, hε2, one_smul, add_comm]
  have e2 : C₁ (C₁ (C₂ (v + ε • C₁ (C₂ v)))) = -C₂ (v + ε • C₁ (C₂ v)) := hq₁ _ (hS₂ _ huS)
  rw [e1, map_smul] at e2
  rw [neg_smul, e2, neg_neg]

theorem eq_zero_of_cosAddSinMul_two_apply_eq_self (C₁ C₂ : E →L[ℝ] E) (hc : Commute C₁ C₂) (S : Submodule ℝ E)
    (hS₁ : ∀ x ∈ S, C₁ x ∈ S) (hS₂ : ∀ x ∈ S, C₂ x ∈ S)
    (hq₁ : ∀ x ∈ S, C₁ (C₁ x) = -x) (hq₂ : ∀ x ∈ S, C₂ (C₂ x) = -x)
    (v : E) (hv : v ∈ S) (θ₁ θ₂ : ℝ) (h : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ v) = v)
    (hp : Real.cos (θ₁ + θ₂) ≠ 1) (hm : Real.cos (θ₁ - θ₂) ≠ 1) : v = 0 := by
  have hM : Commute (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂) (C₁ * C₂) :=
    ((commute_cosAddSinMul (Commute.refl C₁) θ₁).mul_right (commute_cosAddSinMul hc θ₁)).mul_left
      ((commute_cosAddSinMul hc.symm θ₂).mul_right (commute_cosAddSinMul (Commute.refl C₂) θ₂))
  have hMv : (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂) v = v := h
  have hMC : (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂) (C₁ (C₂ v)) = C₁ (C₂ v) := by
    have := congrArg (fun T : E →L[ℝ] E => T v) hM.eq
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [ContinuousLinearMap.mul_apply, this, ← ContinuousLinearMap.mul_apply (cosAddSinMul θ₁ C₁), hMv]
  have part : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (θ₁ + -ε * θ₂) ≠ 1 → v + ε • C₁ (C₂ v) = 0 := by
    intro ε hε hcos
    obtain ⟨huS, hC⟩ := add_smul_apply_apply_mem_and_eq_neg_smul C₁ C₂ hc S hS₁ hS₂ hq₁ hq₂ v hv ε hε
    have hMu : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ (v + ε • C₁ (C₂ v))) = v + ε • C₁ (C₂ v) := by
      show (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂) _ = _
      rw [map_add, map_smul, hMv, hMC]
    have hδ : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
    exact eq_zero_of_cosAddSinMul_apply_eq_self C₁ _ (hq₁ _ huS) _ (cosAddSinMul_add_apply_eq_self C₁ C₂ _ (hq₁ _ huS) (-ε) hδ hC θ₁ θ₂ hMu) hcos
  have h1 := part 1 (Or.inl rfl) (by simpa [sub_eq_add_neg] using hm)
  have h2 := part (-1) (Or.inr rfl) (by simpa using hp)
  have : (2 : ℝ) • v = (v + (1 : ℝ) • C₁ (C₂ v)) + (v + (-1 : ℝ) • C₁ (C₂ v)) := by module
  rw [h1, h2, add_zero] at this
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem eq_zero_of_cosAddSinMul_three_apply_eq_self (C₁ C₂ C₃ : E →L[ℝ] E) (h12 : Commute C₁ C₂) (h13 : Commute C₁ C₃) (h23 : Commute C₂ C₃)
    (S : Submodule ℝ E) (hS₁ : ∀ x ∈ S, C₁ x ∈ S) (hS₂ : ∀ x ∈ S, C₂ x ∈ S) (hS₃ : ∀ x ∈ S, C₃ x ∈ S)
    (hq₁ : ∀ x ∈ S, C₁ (C₁ x) = -x) (hq₂ : ∀ x ∈ S, C₂ (C₂ x) = -x) (hq₃ : ∀ x ∈ S, C₃ (C₃ x) = -x)
    (v : E) (hv : v ∈ S) (θ₁ θ₂ θ₃ : ℝ) (h : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ (cosAddSinMul θ₃ C₃ v)) = v)
    (h1 : Real.cos (θ₁ + θ₂ + θ₃) ≠ 1) (h2 : Real.cos (θ₁ + θ₂ - θ₃) ≠ 1)
    (h3 : Real.cos (θ₁ - θ₂ + θ₃) ≠ 1) (h4 : Real.cos (θ₁ - θ₂ - θ₃) ≠ 1) : v = 0 := by
  have hM : Commute (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂ * cosAddSinMul θ₃ C₃) (C₂ * C₃) :=
    (((commute_cosAddSinMul h12 θ₁).mul_right (commute_cosAddSinMul h13 θ₁)).mul_left
      ((commute_cosAddSinMul (Commute.refl C₂) θ₂).mul_right (commute_cosAddSinMul h23 θ₂))).mul_left
      ((commute_cosAddSinMul h23.symm θ₃).mul_right (commute_cosAddSinMul (Commute.refl C₃) θ₃))
  have hMv : (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂ * cosAddSinMul θ₃ C₃) v = v := h
  have hMC : (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂ * cosAddSinMul θ₃ C₃) (C₂ (C₃ v)) = C₂ (C₃ v) := by
    have := congrArg (fun T : E →L[ℝ] E => T v) hM.eq
    simp only [ContinuousLinearMap.mul_apply] at this
    simp only [ContinuousLinearMap.mul_apply] at hMv ⊢
    rw [this, hMv]
  have part : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (θ₁ + (θ₂ + -ε * θ₃)) ≠ 1 →
      Real.cos (θ₁ - (θ₂ + -ε * θ₃)) ≠ 1 → v + ε • C₂ (C₃ v) = 0 := by
    intro ε hε hc1 hc2
    obtain ⟨huS, hC⟩ := add_smul_apply_apply_mem_and_eq_neg_smul C₂ C₃ h23 S hS₂ hS₃ hq₂ hq₃ v hv ε hε
    have hMu : cosAddSinMul θ₁ C₁ (cosAddSinMul θ₂ C₂ (cosAddSinMul θ₃ C₃ (v + ε • C₂ (C₃ v)))) = v + ε • C₂ (C₃ v) := by
      show (cosAddSinMul θ₁ C₁ * cosAddSinMul θ₂ C₂ * cosAddSinMul θ₃ C₃) _ = _
      rw [map_add, map_smul, hMv, hMC]
    have hδ : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
    rw [cosAddSinMul_apply_cosAddSinMul_apply C₂ C₃ _ (hq₂ _ huS) (-ε) hδ hC θ₂ θ₃] at hMu
    exact eq_zero_of_cosAddSinMul_two_apply_eq_self C₁ C₂ h12 S hS₁ hS₂ hq₁ hq₂ _ huS θ₁ _ hMu hc1 hc2
  have e1 := part 1 (Or.inl rfl) (by ring_nf; ring_nf at h2; exact h2) (by ring_nf; ring_nf at h3; exact h3)
  have e2 := part (-1) (Or.inr rfl) (by ring_nf; ring_nf at h1; exact h1) (by ring_nf; ring_nf at h4; exact h4)
  have : (2 : ℝ) • v = (v + (1 : ℝ) • C₂ (C₃ v)) + (v + (-1 : ℝ) • C₂ (C₃ v)) := by module
  rw [e1, e2, add_zero] at this
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem apply_apply_comm_of_commute {C D : E →L[ℝ] E} (h : Commute C D) (x : E) : C (D x) = D (C x) := by
  rw [← ContinuousLinearMap.mul_apply, h.eq, ContinuousLinearMap.mul_apply]

theorem neg_cosAddSinMul_apply (θ : ℝ) (C : E →L[ℝ] E) (x : E) : -(cosAddSinMul θ C x) = cosAddSinMul (θ + Real.pi) C x := by
  simp only [cosAddSinMul_apply, Real.cos_add_pi, Real.sin_add_pi, neg_smul]; abel

section
variable [CompleteSpace E]
theorem exp_smul_apply_of_apply_eq_zero {K : E →L[ℝ] E} (hK : K * K * K = -K) {x : E} (hx : K x = 0) (a : ℝ) :
    NormedSpace.exp (a • K) x = x := by
  rw [exp_smul_of_cube_eq_neg K hK a]; simp [hx]

theorem exp_smul_apply_of_apply_apply_eq_neg {K : E →L[ℝ] E} (hK : K * K * K = -K) {x : E} (hx : K (K x) = -x) (a : ℝ) :
    NormedSpace.exp (a • K) x = cosAddSinMul a K x := by
  rw [exp_smul_of_cube_eq_neg K hK a, cosAddSinMul_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, hx]
  module

theorem cube_eq_neg_of_mul_self_eq_neg_one {J : E →L[ℝ] E} (hJ : J * J = -1) : J * J * J = -J := by
  rw [hJ, neg_mul, one_mul]

theorem exp_smul_apply_of_mul_self_eq_neg_one {J : E →L[ℝ] E} (hJ : J * J = -1) (a : ℝ) (x : E) :
    NormedSpace.exp (a • J) x = cosAddSinMul a J x :=
  exp_smul_apply_of_apply_apply_eq_neg (cube_eq_neg_of_mul_self_eq_neg_one hJ) (by rw [← ContinuousLinearMap.mul_apply, hJ]; rfl) a

theorem eq_zero_of_reflection_exp_exp_apply_eq_self (J K K' : E →L[ℝ] E) (hJ : J * J = -1) (hK : K * K * K = -K) (hJK : Commute J K)
    (hJK' : Commute J K') (hKK' : Commute K K') (hK'K : ∀ x, K' (K x) = 0)
    (x : E) (hx1 : K' x = 0) (hx2 : K (K x) = -x) (θ a : ℝ)
    (h : (1 + (2 : ℝ) • (K * K) + (2 : ℝ) • (K' * K')) (NormedSpace.exp (θ • J) (NormedSpace.exp (a • K) x)) = x)
    (hp : Real.cos (θ + Real.pi + a) ≠ 1) (hm : Real.cos (θ + Real.pi - a) ≠ 1) : x = 0 := by
  let S : Submodule ℝ E := LinearMap.ker (K' : E →ₗ[ℝ] E) ⊓ LinearMap.ker ((K * K + 1 : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have memS : ∀ z, z ∈ S ↔ K' z = 0 ∧ K (K z) + z = 0 := by
    intro z; simp [S, LinearMap.mem_ker, ContinuousLinearMap.mul_apply]
  have hS : ∀ C : E →L[ℝ] E, Commute C K → Commute C K' → ∀ z ∈ S, C z ∈ S := by
    intro C h1 h2 z hz
    rw [memS] at hz ⊢
    refine ⟨by rw [← apply_apply_comm_of_commute h2, hz.1, map_zero], ?_⟩
    rw [← apply_apply_comm_of_commute h1, ← apply_apply_comm_of_commute h1, ← map_add, hz.2, map_zero]
  have hxS : x ∈ S := (memS x).2 ⟨hx1, by rw [hx2]; abel⟩
  have sqS : ∀ z ∈ S, K (K z) = -z := fun z hz => eq_neg_of_add_eq_zero_left ((memS z).1 hz).2
  have hJq : ∀ z : E, J (J z) = -z := fun z => by rw [← ContinuousLinearMap.mul_apply, hJ]; rfl
  have hyS : cosAddSinMul a K x ∈ S := S.add_mem (S.smul_mem _ hxS) (S.smul_mem _ (hS K (Commute.refl K) hKK' x hxS))
  have hzS : cosAddSinMul θ J (cosAddSinMul a K x) ∈ S := S.add_mem (S.smul_mem _ hyS) (S.smul_mem _ (hS J hJK hJK' _ hyS))
  rw [exp_smul_apply_of_apply_apply_eq_neg hK hx2, exp_smul_apply_of_mul_self_eq_neg_one hJ] at h
  have hM : (1 + (2 : ℝ) • (K * K) + (2 : ℝ) • (K' * K')) (cosAddSinMul θ J (cosAddSinMul a K x)) = -cosAddSinMul θ J (cosAddSinMul a K x) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply, sqS _ hzS, ((memS _).1 hzS).1, map_zero, smul_zero, add_zero]
    module
  rw [hM, neg_cosAddSinMul_apply] at h
  exact eq_zero_of_cosAddSinMul_two_apply_eq_self J K hJK S (hS J hJK hJK') (hS K (Commute.refl K) hKK') (fun z _ => hJq z) sqS x hxS
    (θ + Real.pi) a h hp hm
end

end ExponentialProductFixedVectors
end MonopoleEquations
