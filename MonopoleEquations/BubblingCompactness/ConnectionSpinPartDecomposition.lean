import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ConnectionSpinGaugeSplitting
open MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSum_ext {u w : OrthogonalSum W W'} (h1 : orthogonalSumFst W W' u = orthogonalSumFst W W' w) (h2 : orthogonalSumSnd W W' u = orthogonalSumSnd W W' w) :
    u = w := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

@[simp] theorem orthogonalSumFst_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : orthogonalSumFst W W' (orthogonalSumProd f g a) = f a := rfl
@[simp] theorem orthogonalSumSnd_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : orthogonalSumSnd W W' (orthogonalSumProd f g a) = g a := rfl

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]

theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (u : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ u i = κ (u i) := by
  simp [pullbackTensorMap, ite_smul]

theorem piLp_ext {ι : Type} [Fintype ι] {u w : PiLp 2 (fun _ : ι => W)} (h : ∀ i, u i = w i) :
    u = w := (WithLp.ext_iff 2).2 (funext h)

theorem imCoords_add (p p' : ℍ) (a : Fin 3) : imCoords (p + p') a = imCoords p a + imCoords p' a := by
  fin_cases a <;> simp [imCoords]
theorem imCoords_sub (p p' : ℍ) (a : Fin 3) : imCoords (p - p') a = imCoords p a - imCoords p' a := by
  fin_cases a <;> simp [imCoords]
theorem imCoords_smul (t : ℝ) (p : ℍ) (a : Fin 3) : imCoords (t • p) a = t * imCoords p a := by
  fin_cases a <;> simp [imCoords]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def selfDualSpinPart (p : ℍ) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  piLpCLM fun a => ∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a • piLpProj (InfinitesimalGaugeAlgebra r s) b

theorem selfDualSpinPart_apply (p : ℍ) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (a : Fin 3) :
    selfDualSpinPart p w a = ∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a • w b := by
  simp [selfDualSpinPart]

theorem selfDualSpinPart_add (p p' : ℍ) : (selfDualSpinPart (p + p') : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)) = selfDualSpinPart p + selfDualSpinPart p' := by
  refine ContinuousLinearMap.ext fun w => piLp_ext fun a => ?_
  rw [ContinuousLinearMap.add_apply]
  change _ = selfDualSpinPart p w a + selfDualSpinPart p' w a
  simp only [selfDualSpinPart_apply, add_mul, mul_add, imCoords_sub, imCoords_add, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

theorem selfDualSpinPart_smul (t : ℝ) (p : ℍ) : (selfDualSpinPart (t • p) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)) = t • selfDualSpinPart p := by
  refine ContinuousLinearMap.ext fun w => piLp_ext fun a => ?_
  rw [ContinuousLinearMap.smul_apply]
  change _ = t • selfDualSpinPart p w a
  simp only [selfDualSpinPart_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, imCoords_smul, Finset.smul_sum, smul_smul]

def domainSpinPart (P : QuaternionicRepresentation r s V) (p : ℍ) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.quaternionMul p ∘L orthogonalSumFst _ _)
    (orthogonalSumProd (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) →L[ℝ] InfinitesimalGaugeAlgebra r s) (selfDualSpinPart p ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)

theorem domainSpinPart_add (P : QuaternionicRepresentation r s V) (p p' : ℍ) : domainSpinPart P (p + p') = domainSpinPart P p + domainSpinPart P p' := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp [domainSpinPart]
  · simp [domainSpinPart]
  · simp [domainSpinPart, selfDualSpinPart_add]

theorem domainSpinPart_smul (P : QuaternionicRepresentation r s V) (t : ℝ) (p : ℍ) : domainSpinPart P (t • p) = t • domainSpinPart P p := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp [domainSpinPart]
  · simp [domainSpinPart]
  · simp [domainSpinPart, selfDualSpinPart_smul]

def domainSpinPartLinearMap (P : QuaternionicRepresentation r s V) : ℍ →ₗ[ℝ] (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) where
  toFun := domainSpinPart P
  map_add' := domainSpinPart_add P
  map_smul' := fun t p => domainSpinPart_smul P t p

theorem domainFiberConnection_eq_add_domainSpinPart (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    P.domainFiberConnection e A x i = P.infinitesimalActionDomain (A x i) + domainSpinPart P (e.selfDualConnectionForm x i) := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · change P.quaternionMul (e.selfDualConnectionForm x i) (orthogonalSumFst _ _ u) + P.infinitesimalAction (A x i) (orthogonalSumFst _ _ u) =
      P.infinitesimalAction (A x i) (orthogonalSumFst _ _ u) + P.quaternionMul (e.selfDualConnectionForm x i) (orthogonalSumFst _ _ u)
    exact add_comm _ _
  · change InfinitesimalGaugeAlgebra.bracket (A x i) (orthogonalSumFst _ _ (orthogonalSumSnd _ _ u)) = InfinitesimalGaugeAlgebra.bracket (A x i) (orthogonalSumFst _ _ (orthogonalSumSnd _ _ u)) + 0
    exact (add_zero _).symm
  · refine piLp_ext fun a => ?_
    change InfinitesimalGaugeAlgebra.bracket (A x i) (orthogonalSumSnd _ _ (orthogonalSumSnd _ _ u) a) + _ =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (A x i)) (orthogonalSumSnd _ _ (orthogonalSumSnd _ _ u)) a + selfDualSpinPart (e.selfDualConnectionForm x i) (orthogonalSumSnd _ _ (orthogonalSumSnd _ _ u)) a
    rw [selfDualTensorMap_one_apply, selfDualSpinPart_apply]
    simp

def domainSpinCoeff (P : QuaternionicRepresentation r s V) (c : Fin 4 × Fin 4) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  domainSpinPart P ((1 / 4 : ℝ) • (quaternionBasis c.2 * star (quaternionBasis c.1)))

theorem domainSpinPart_selfDualConnectionForm (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    domainSpinPart P (e.selfDualConnectionForm x i) = ∑ c, e.connectionCoeff i c.1 c.2 x • domainSpinCoeff P c := by
  change domainSpinPartLinearMap P (e.selfDualConnectionForm x i) = _
  rw [Frame.selfDualConnectionForm, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  show _ = e.connectionCoeff i j k x • domainSpinPartLinearMap P ((1 / 4 : ℝ) • (quaternionBasis k * star (quaternionBasis j)))
  rw [map_smul, smul_smul]
  congr 1; ring

def cotangentConnectionCoeff (c : Fin 4 × Fin 4) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  piLpCLM fun j => (if j = c.1 then (-1 : ℝ) else 0) • piLpProj (InfinitesimalGaugeAlgebra r s) c.2

theorem cotangentConnectionCoeff_apply (c : Fin 4 × Fin 4) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (j : Fin 4) :
    cotangentConnectionCoeff c w j = if j = c.1 then -w c.2 else 0 := by
  by_cases h : j = c.1 <;> simp [cotangentConnectionCoeff, h]

theorem sum_smul_cotangentConnectionCoeff_apply (f : Fin 4 → Fin 4 → ℝ) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (j : Fin 4) :
    (∑ c : Fin 4 × Fin 4, f c.1 c.2 • cotangentConnectionCoeff c w) j = -∑ k, f j k • w k := by
  have h : ∀ c : Fin 4 × Fin 4, (f c.1 c.2 • cotangentConnectionCoeff c w) j = if c.1 = j then -(f j c.2 • w c.2) else 0 := by
    rintro ⟨a, k⟩
    by_cases h : a = j
    · subst h; simp [cotangentConnectionCoeff_apply]
    · simp [cotangentConnectionCoeff_apply, Ne.symm h, h]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [h]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [← Finset.sum_neg_distrib]

def targetSpinCoeff (P : QuaternionicRepresentation r s V) (c : Fin 4 × Fin 4) : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (P.quaternionMul ((-1 / 4 : ℝ) • (star (quaternionBasis c.1) * quaternionBasis c.2)) ∘L orthogonalSumFst _ _) (cotangentConnectionCoeff c ∘L orthogonalSumSnd _ _)

theorem quaternionMul_antiSelfDualConnectionForm (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    P.quaternionMul (e.antiSelfDualConnectionForm x i) = ∑ c : Fin 4 × Fin 4, e.connectionCoeff i c.1 c.2 x •
      P.quaternionMul ((-1 / 4 : ℝ) • (star (quaternionBasis c.1) * quaternionBasis c.2)) := by
  rw [Frame.antiSelfDualConnectionForm, map_neg, map_sum, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, smul_smul, ← neg_smul]
  congr 1; ring

theorem targetFiberConnection_eq_add_sum_targetSpinCoeff (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    P.targetFiberConnection e A x i = P.infinitesimalActionTarget (A x i) + ∑ c, e.connectionCoeff i c.1 c.2 x • targetSpinCoeff P c := by
  refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ ?_
  · rw [ContinuousLinearMap.add_apply, map_add, ContinuousLinearMap.sum_apply, map_sum]
    change P.quaternionMul (e.antiSelfDualConnectionForm x i) (orthogonalSumFst _ _ u) + P.infinitesimalAction (A x i) (orthogonalSumFst _ _ u) = P.infinitesimalAction (A x i) (orthogonalSumFst _ _ u) + _
    rw [quaternionMul_antiSelfDualConnectionForm, add_comm, ContinuousLinearMap.sum_apply]
    rfl
  · refine piLp_ext fun j => ?_
    rw [ContinuousLinearMap.add_apply, map_add, ContinuousLinearMap.sum_apply, map_sum]
    have hs : ∑ c, orthogonalSumSnd _ _ ((e.connectionCoeff i c.1 c.2 x • targetSpinCoeff P c) u) =
        ∑ c : Fin 4 × Fin 4, e.connectionCoeff i c.1 c.2 x • cotangentConnectionCoeff c (orthogonalSumSnd _ _ u) := Finset.sum_congr rfl fun c _ => rfl
    rw [hs]
    change InfinitesimalGaugeAlgebra.bracket (A x i) (orthogonalSumSnd _ _ u j) - (∑ k, e.connectionCoeff i j k x • piLpProj _ k) (orthogonalSumSnd _ _ u) =
      pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (A x i)) (orthogonalSumSnd _ _ u) j + (∑ c : Fin 4 × Fin 4, e.connectionCoeff i c.1 c.2 x • cotangentConnectionCoeff c (orthogonalSumSnd _ _ u)) j
    have h := sum_smul_cotangentConnectionCoeff_apply (fun a k => e.connectionCoeff i a k x) (orthogonalSumSnd _ _ u) j
    simp only at h
    rw [cotangentTensorMap_one_apply, h, sub_eq_add_neg, ContinuousLinearMap.sum_apply]
    simp
end

end MonopoleEquations.ConnectionSpinGaugeSplitting
