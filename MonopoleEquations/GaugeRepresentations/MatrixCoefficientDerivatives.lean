import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace RepresentationMatrixDeriv
variable {r s : ℕ}

theorem rightMatrixAction_apply {ι : Type} [Fintype ι] (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl

def rightMatrixActionCLM (ι : Type) [Fintype ι] : (ι → ι → ℍ) →L[ℝ] (QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι) :=
  LinearMap.toContinuousLinearMap
  { toFun := QuaternionInnerProductSpace.rightMatrixAction
    map_add' := fun M N => by
      ext v : 1; refine PiLp.ext fun i => ?_
      simp [rightMatrixAction_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c M => by
      ext v : 1; refine PiLp.ext fun i => ?_
      simp [rightMatrixAction_apply, Finset.smul_sum] }

theorem rightMatrixActionCLM_apply {ι : Type} [Fintype ι] (M : ι → ι → ℍ) : rightMatrixActionCLM ι M = QuaternionInnerProductSpace.rightMatrixAction M := rfl

theorem infinitesimalAction_ofMatrix_apply {ι : Type} [Fintype ι] (M : GaugeAmbientAlgebra r s → ι → ι → ℍ) (hM : DifferentiableAt ℝ M 1)
    (ξ : InfinitesimalGaugeAlgebra r s) (D : ι → ι → ℍ)
    (hD : HasDerivAt (fun t : ℝ => M (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) D 0) (v : QuaternionInnerProductSpace ι) (i : ι) :
    (QuaternionicRepresentation.ofMatrix M).infinitesimalAction ξ v i = ∑ j, v j * D i j := by
  have hact : (QuaternionicRepresentation.ofMatrix M).groupAction = fun g => rightMatrixActionCLM ι (M g) := rfl
  have h1 : HasFDerivAt (QuaternionicRepresentation.ofMatrix M).groupAction ((rightMatrixActionCLM ι).comp (fderiv ℝ M 1)) 1 := by
    rw [hact]; exact (rightMatrixActionCLM ι).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hM.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (1 : GaugeAmbientAlgebra r s) + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)).const_add (1 : GaugeAmbientAlgebra r s)
  have h2 : HasDerivAt (fun t : ℝ => M (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (fderiv ℝ M 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    hM.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have h3 := h2.unique hD
  simp only [QuaternionicRepresentation.infinitesimalAction, ContinuousLinearMap.comp_apply, h1.fderiv, h3, rightMatrixActionCLM_apply, rightMatrixAction_apply]

def complexMulMatrixEntryCLM (a b : Fin 2) : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun z => complexMulMatrix z a b
    map_add' := fun z w => by fin_cases a <;> fin_cases b <;> simp [complexMulMatrix] <;> ring
    map_smul' := fun c z => by fin_cases a <;> fin_cases b <;> simp [complexMulMatrix] }
theorem complexMulMatrixEntryCLM_apply (a b : Fin 2) (z : ℂ) : complexMulMatrixEntryCLM a b z = complexMulMatrix z a b := rfl

def imCoordCLM (k : Fin 3) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => imCoords p k
    map_add' := fun p q => by fin_cases k <;> simp [imCoords]
    map_smul' := fun c p => by fin_cases k <;> simp [imCoords] }
theorem imCoordCLM_apply (k : Fin 3) (p : ℍ) : imCoordCLM k p = imCoords p k := rfl

def quaternionCoordCLM (m : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => quaternionCoords p m
    map_add' := fun p q => by fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c p => by fin_cases m <;> simp [quaternionCoords] }
theorem quaternionCoordCLM_apply (m : Fin 4) (p : ℍ) : quaternionCoordCLM m p = quaternionCoords p m := rfl

def conjToQuaternionCLM : ℂ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun z => quaternionMk z.re (-z.im) 0 0
    map_add' := fun z w => by ext <;> simp <;> ring
    map_smul' := fun c z => by ext <;> simp }
theorem conjToQuaternionCLM_apply (z : ℂ) : conjToQuaternionCLM z = quaternionMk z.re (-z.im) 0 0 := rfl

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := fun p q => star_add p q
    map_smul' := fun c p => by ext <;> simp }
theorem quaternionStarCLM_apply (p : ℍ) : quaternionStarCLM p = star p := rfl

theorem differentiable_complexMulMatrix_apply (a b : Fin 2) : Differentiable ℝ fun z : ℂ => complexMulMatrix z a b := (complexMulMatrixEntryCLM a b).differentiable
theorem differentiable_star : Differentiable ℝ fun p : ℍ => star p := quaternionStarCLM.differentiable
theorem differentiable_conjImMatrix_apply (k l : Fin 3) : Differentiable ℝ fun g : ℍ => conjImMatrix g k l :=
  (imCoordCLM k).differentiable.comp (((differentiable_id.mul_const (imaginaryUnits l))).mul differentiable_star)
theorem differentiable_leftRightMulMatrix_apply (m n : Fin 4) : Differentiable ℝ fun p : ℍ × ℍ => leftRightMulMatrix p.1 p.2 m n :=
  (quaternionCoordCLM m).differentiable.comp ((differentiable_fst.mul_const (quaternionBasis n)).mul (differentiable_star.comp differentiable_snd))

theorem hasDerivAt_one_add_smul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (x : E) :
    HasDerivAt (fun t : ℝ => (1 : E) + t • x) x 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const x).const_add (1 : E)

theorem hasDerivAt_star_one_add_smul (x : ℍ) : HasDerivAt (fun t : ℝ => star ((1:ℍ) + t • x)) (star x) 0 :=
  quaternionStarCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_one_add_smul x)

theorem hasDerivAt_complexMulMatrix_one_add_smul (z : ℂ) (a b : Fin 2) : HasDerivAt (fun t : ℝ => complexMulMatrix (1 + t • z) a b) (complexMulMatrix z a b) 0 :=
  (complexMulMatrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_one_add_smul z)

theorem hasDerivAt_quaternionMk_conj_one_add_smul (z : ℂ) : HasDerivAt (fun t : ℝ => quaternionMk (1 + t • z).re (-(1 + t • z).im) 0 0) (conjToQuaternionCLM z) 0 :=
  conjToQuaternionCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_one_add_smul z)

theorem hasDerivAt_conjImMatrix (y : ℍ) (k l : Fin 3) : HasDerivAt (fun t : ℝ => conjImMatrix (1 + t • y) k l)
    (imCoords (y * imaginaryUnits l + imaginaryUnits l * star y) k) 0 := by
  have h := ((hasDerivAt_one_add_smul y).mul_const (imaginaryUnits l)).mul (hasDerivAt_star_one_add_smul y)
  have h2 := (imCoordCLM k).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  exact h2.congr_deriv (by simp [imCoordCLM_apply])

theorem hasDerivAt_leftRightMulMatrix (y z : ℍ) (m n : Fin 4) : HasDerivAt (fun t : ℝ => leftRightMulMatrix (1 + t • y) (1 + t • z) m n)
    (quaternionCoords (y * quaternionBasis n + quaternionBasis n * star z) m) 0 := by
  have h := ((hasDerivAt_one_add_smul y).mul_const (quaternionBasis n)).mul (hasDerivAt_star_one_add_smul z)
  have h2 := (quaternionCoordCLM m).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  exact h2.congr_deriv (by simp [quaternionCoordCLM_apply])

end RepresentationMatrixDeriv
end MonopoleEquations
