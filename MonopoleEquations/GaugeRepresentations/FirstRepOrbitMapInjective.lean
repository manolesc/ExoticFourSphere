import MonopoleEquations.GaugeRepresentations.FirstRepOrbitMap
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepOrbitMapInjectivity

theorem re_imI_imJ_imK_eq_zero_of_eq_zero {q : ℍ} (h : q = 0) : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
  subst h; simp

theorem eq_zero_of_quaternionicOrbitMap_coords_eq_zero {τ : ℝ} (hτ : τ * τ = 1 / 2) {a0 a1 a2 b0 b1 b2 p : ℍ}
    (ex0 : -(a0 * imaginaryUnits 0 + a1 * imaginaryUnits 1 + a2 * imaginaryUnits 2) = 0)
    (e00 : -(a0 * (imaginaryUnits 0 * imaginaryUnits 0) + a1 * (imaginaryUnits 0 * imaginaryUnits 1) + a2 * (imaginaryUnits 0 * imaginaryUnits 2)) = 0)
    (e01 : (2 : ℝ) • (b2 * imaginaryUnits 0) - τ • (p * imaginaryUnits 1) = 0)
    (e02 : -((2 : ℝ) • (b1 * imaginaryUnits 0)) - τ • (p * imaginaryUnits 2) = 0)
    (e10 : (2 * τ) • (b1 * imaginaryUnits 2) - (2 * τ) • (b2 * imaginaryUnits 1) + p * imaginaryUnits 0 = 0)
    (e11 : τ • (-(a0 * (imaginaryUnits 1 * imaginaryUnits 0) + a1 * (imaginaryUnits 1 * imaginaryUnits 1) + a2 * (imaginaryUnits 1 * imaginaryUnits 2))
      - (2 : ℝ) • (b0 * imaginaryUnits 2)) = 0)
    (e12 : τ • (-(a0 * (imaginaryUnits 2 * imaginaryUnits 0) + a1 * (imaginaryUnits 2 * imaginaryUnits 1) + a2 * (imaginaryUnits 2 * imaginaryUnits 2))
      + (2 : ℝ) • (b0 * imaginaryUnits 1)) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ p = 0 := by
  have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at hτ
  rw [smul_eq_zero] at e11 e12
  replace e11 := e11.resolve_left hτ0
  replace e12 := e12.resolve_left hτ0
  obtain ⟨x1, x2, x3, x4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero ex0
  obtain ⟨y1, y2, y3, y4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e00
  obtain ⟨z1, z2, z3, z4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e11
  obtain ⟨w1, w2, w3, w4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e12
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    at x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 w1 w2 w3 w4
  have hb1 : b1 = (τ / 2) • (p * imaginaryUnits 1) := by
    obtain ⟨u1, u2, u3, u4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e02
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      at u1 u2 u3 u4
    ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      linarith
  have hb2 : b2 = (τ / 2) • (p * imaginaryUnits 2) := by
    obtain ⟨u1, u2, u3, u4⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e01
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      at u1 u2 u3 u4
    ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      linarith
  subst hb1 hb2
  obtain ⟨hre, himI, himJ, himK⟩ := re_imI_imJ_imK_eq_zero_of_eq_zero e10
  simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    at hre himI himJ himK
  have hp : p = 0 := by
    have h2 : τ ^ 2 = 1 / 2 := by rw [sq]; exact hτ
    ring_nf at hre himI himJ himK
    rw [h2] at hre himI himJ himK
    ext <;> simp <;> linarith
  subst hp
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, rfl⟩ <;> ext <;> simp <;> linarith

theorem div_sqrt_two_mul_self_of_isSign {σ : ℝ} (h : IsSign σ) : (σ / √2) * (σ / √2) = 1 / 2 := by
  have h2 : σ * σ = 1 := by rcases h with rfl | rfl <;> norm_num
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, h2, hs]

theorem finrank_coords_eq_finrank_quaternionInnerProductSpace : Module.finrank ℝ (Fin 4 → InfinitesimalGaugeAlgebra 2 2) = Module.finrank ℝ (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) := by
  rw [Module.finrank_pi_fintype, (WithLp.linearEquiv 2 ℝ (BifundamentalIndex ⊕ Fin 2 → ℍ)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace, Quaternion.finrank_eq_four]

theorem quaternionicOrbitMap_firstRepBasePoint_injective [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] {σ : ℝ} (hσ : IsSign σ) :
    Function.Injective (bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ)) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
  have e : ∀ j, bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ) ξ j = 0 := fun j => by rw [h]; rfl
  obtain ⟨h00, h01, h02, h10, h11, h12, hp⟩ := eq_zero_of_quaternionicOrbitMap_coords_eq_zero (div_sqrt_two_mul_self_of_isSign hσ)
    ((quaternionicOrbitMap_firstRepBasePoint_inr_zero σ ξ).symm.trans (e _)) ((quaternionicOrbitMap_firstRepBasePoint_inl_zero_zero σ ξ).symm.trans (e _)) ((quaternionicOrbitMap_firstRepBasePoint_inl_zero_one σ ξ).symm.trans (e _))
    ((quaternionicOrbitMap_firstRepBasePoint_inl_zero_two σ ξ).symm.trans (e _)) ((quaternionicOrbitMap_firstRepBasePoint_inl_one_zero σ ξ).symm.trans (e _)) ((quaternionicOrbitMap_firstRepBasePoint_inl_one_one σ ξ).symm.trans (e _))
    ((quaternionicOrbitMap_firstRepBasePoint_inl_one_two σ ξ).symm.trans (e _))
  have ht := (quaternionicOrbitMap_firstRepBasePoint_inr_one σ ξ).symm.trans (e _)
  apply eq_zero_of_quaternionOfCoords_eq_zero
  rintro (⟨a, k⟩ | b)
  · fin_cases a <;> fin_cases k <;> assumption
  · fin_cases b <;> assumption

end FirstRepOrbitMapInjectivity
open FirstRepOrbitMapInjectivity

theorem firstRepBasePointOrbitMapBijective [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : FirstRepBasePointOrbitMapBijective := fun σ hσ =>
  ⟨quaternionicOrbitMap_firstRepBasePoint_injective hσ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_coords_eq_finrank_quaternionInnerProductSpace
    (f := (bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint σ)).toLinearMap)).1 (quaternionicOrbitMap_firstRepBasePoint_injective hσ)⟩

instance instFactFirstRepBasePointOrbitMapBijective [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : Fact FirstRepBasePointOrbitMapBijective := ⟨firstRepBasePointOrbitMapBijective⟩

end MonopoleEquations
