import MonopoleEquations.GaugeRepresentations.FirstRepBasePointStabilizer
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepBasePoint

theorem quaternionMul_apply (p : ℍ) (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul p w i = p * w i := rfl

theorem norm_firstRepBasePoint_sq {σ : ℝ} (hσ : IsSign σ) : ‖firstRepBasePoint σ‖ ^ 2 = 3 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  change normSqSum (seedBifundamentalBlock (σ / √2)) + normSqSum seedDoubletBlock = 3
  rw [normSqSum_seedBifundamentalBlock (div_sqrt_two_mul_self_of_isSign hσ), normSqSum_seedDoubletBlock]; norm_num

theorem couplingScale_momentMap_firstRepBasePoint [Fact BifundamentalDoubletFirstRepMomentMapEq] {σ : ℝ} (hσ : IsSign σ) (t₀ t' : ℝ) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k) =
      if k = 0 then InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0)) else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) (firstRepBasePoint σ) k
  have hτ := div_sqrt_two_mul_self_of_isSign hσ
  ext α
  rcases α with ⟨a, j⟩ | b
  · change doubletCouplings t₀ t' (GaugeAlgebraBasisIndex.factor (.inl (a, j))) * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inl (a, j)) = _
    fin_cases a
    · change _ * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inl (0, j)) = _
      rw [h1 j]
      change _ * (bifundamentalMomentFirst (seedBifundamentalBlock (σ / √2)) k j + doubletMomentSp seedDoubletBlock k j) = _
      rw [bifundamentalMomentFirst_add_doubletMomentSp_seed hτ]
      fin_cases k <;> fin_cases j <;> simp [doubletCouplings, GaugeAlgebraBasisIndex.factor, InfinitesimalGaugeAlgebra.basisVector]
    · change _ * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inl (1, j)) = _
      rw [h2 j]
      change _ * bifundamentalMomentSecond (seedBifundamentalBlock (σ / √2)) k j = _
      rw [bifundamentalMomentSecond_seedBifundamentalBlock hτ]
      fin_cases k <;> fin_cases j <;> simp [doubletCouplings, GaugeAlgebraBasisIndex.factor, InfinitesimalGaugeAlgebra.basisVector]
  · change doubletCouplings t₀ t' (GaugeAlgebraBasisIndex.factor (.inr b)) * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inr b) = _
    fin_cases b
    · change _ * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inr 0) = _
      rw [h3]; change _ * bifundamentalMomentCircle (seedBifundamentalBlock (σ / √2)) k = _
      rw [bifundamentalMomentCircle_seedBifundamentalBlock]; fin_cases k <;> simp [InfinitesimalGaugeAlgebra.basisVector]
    · change _ * bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint σ) k (.inr 1) = _
      rw [h4]; change _ * doubletMomentCircle seedDoubletBlock k = _
      rw [doubletMomentCircle_seedDoubletBlock]; fin_cases k <;> simp [InfinitesimalGaugeAlgebra.basisVector]

theorem doubletFirstDefect_firstRepBasePoint {σ : ℝ} (hσ : IsSign σ) (t₀ t' : ℝ) : doubletFirstDefect t₀ t' (firstRepBasePoint σ) = 0 := by
  change doubletFirstSumOfSquares (seedBifundamentalBlock (σ / √2)) seedDoubletBlock + (t₀ - 1) * vectorEntriesSqSum (bifundamentalMomentCircle (seedBifundamentalBlock (σ / √2))) + (t' - 2) * vectorEntriesSqSum (doubletMomentCircle seedDoubletBlock) = 0
  rw [doubletFirstSumOfSquares_seedBlocks (div_sqrt_two_mul_self_of_isSign hσ)]
  simp [vectorEntriesSqSum, bifundamentalMomentCircle_seedBifundamentalBlock, doubletMomentCircle_seedDoubletBlock]

theorem bifundamentalSumConj_inl (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) (k : Fin 3) :
    bifundamentalSumConj v (.inl (a, k)) = if a = 0 then v (.inl (a, k)) else -v (.inl (a, k)) := by
  simp only [bifundamentalSumConj, QuaternionInnerProductSpace.rightMatrixAction]
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Fintype.sum_sum_type]
  simp only [blockDiagonal, bifundamentalConjSign, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases a <;> fin_cases k <;> simp

theorem bifundamentalSumConj_inr (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) : bifundamentalSumConj v (.inr b) = v (.inr b) := by
  simp only [bifundamentalSumConj, QuaternionInnerProductSpace.rightMatrixAction]
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Fintype.sum_sum_type]
  simp only [blockDiagonal, Fin.sum_univ_two]
  fin_cases b <;> simp

theorem bifundamentalSumConj_firstRepBasePoint (σ : ℝ) : bifundamentalSumConj (firstRepBasePoint σ) = firstRepBasePoint (-σ) := by
  ext i : 1
  rcases i with ⟨a, k⟩ | b
  · rw [bifundamentalSumConj_inl, firstRepBasePoint_inl, firstRepBasePoint_inl]
    fin_cases a
    · simp [seedBifundamentalBlock]
    · fin_cases k <;> simp [seedBifundamentalBlock, neg_div]
  · rw [bifundamentalSumConj_inr]; rfl

theorem quaternionMul_groupAction_diag_firstRepBasePoint {σ : ℝ} (_hσ : IsSign σ) (p : ℍ) (hp : ‖p‖ = 1) (hJ : p.imJ = 0) (hK : p.imK = 0) :
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (![p, p], 1) (firstRepBasePoint σ)) = firstRepBasePoint σ := by
  have hu : p.re ^ 2 + p.imI ^ 2 = 1 := by
    have := quaternion_norm_sq_eq_coords p; rw [hp, hJ, hK] at this; linarith
  have hu2 : (p.re ^ 2 + p.imI ^ 2) ^ 2 = 1 := by rw [hu]; norm_num
  ext i : 1
  rw [quaternionMul_apply]
  rcases i with ⟨a, k⟩ | b
  · rw [groupAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [firstRepBasePoint_inl, conjImMatrix, imCoords, complexMulMatrix, seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hJ, hK] <;> ext <;> simp [hJ, hK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      first | ring1 | (right; ring1) | (left; ring1) | linear_combination hu | linear_combination hu2 | linear_combination (σ / √2) * hu2
  · rw [groupAction_inr]
    fin_cases b <;> simp [apply_inr, complexMulMatrix, seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hJ, hK] <;> ext <;> simp [hJ, hK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      first | ring1 | (right; ring1) | (left; ring1) | linear_combination hu | linear_combination hu2 | linear_combination (σ / √2) * hu2

end FirstRepBasePoint
open FirstRepBasePoint

theorem firstRepBasePointMomentProperties_holds [Fact BifundamentalDoubletFirstRepMomentMapEq] : FirstRepBasePointMomentProperties := fun _ hσ =>
  ⟨norm_firstRepBasePoint_sq hσ, couplingScale_momentMap_firstRepBasePoint hσ, doubletFirstDefect_firstRepBasePoint hσ, bifundamentalSumConj_firstRepBasePoint _, quaternionMul_groupAction_diag_firstRepBasePoint hσ⟩

instance instFactFirstRepBasePointMomentProperties [Fact BifundamentalDoubletFirstRepMomentMapEq] : Fact FirstRepBasePointMomentProperties := ⟨firstRepBasePointMomentProperties_holds⟩

theorem firstRepBasePointStabilizerTrivial_holds [Fact BifundamentalDoubletFirstRepKernel] [Fact ConjImMatrixKernelSign] : FirstRepBasePointStabilizerTrivial := by
  intro σ hσ g hg hfix
  obtain ⟨G, Z⟩ := g
  exact ((Fact.out : BifundamentalDoubletFirstRepKernel) _ hg).2 (eq_centralElement_of_groupAction_firstRepBasePoint hσ G Z hg hfix)

instance instFactFirstRepBasePointStabilizerTrivial [Fact BifundamentalDoubletFirstRepKernel] [Fact ConjImMatrixKernelSign] : Fact FirstRepBasePointStabilizerTrivial :=
  ⟨firstRepBasePointStabilizerTrivial_holds⟩

end MonopoleEquations
