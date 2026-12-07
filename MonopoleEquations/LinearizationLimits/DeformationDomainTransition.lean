import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumMk_fst (a : W) (b : W') : (orthogonalSumMk a b).fst = a := rfl
@[simp] theorem orthogonalSumMk_snd (a : W) (b : W') : (orthogonalSumMk a b).snd = b := rfl
theorem orthogonalSumMk_add_orthogonalSumMk (a b : W) (c d : W') : orthogonalSumMk a c + orthogonalSumMk b d = orthogonalSumMk (a + b) (c + d) := rfl
theorem smul_orthogonalSumMk (τ : ℝ) (a : W) (c : W') : τ • orthogonalSumMk a c = orthogonalSumMk (τ • a) (τ • c) := rfl
theorem orthogonalSumMk_zero : (orthogonalSumMk (0 : W) (0 : W')) = 0 := rfl
theorem orthogonalSumMk_fst_snd (z : OrthogonalSum W W') : orthogonalSumMk z.fst z.snd = z := rfl
@[simp] theorem orthogonalSum_fst_add (z z' : OrthogonalSum W W') : (z + z').fst = z.fst + z'.fst := rfl
@[simp] theorem orthogonalSum_snd_add (z z' : OrthogonalSum W W') : (z + z').snd = z.snd + z'.snd := rfl
@[simp] theorem orthogonalSum_fst_smul (c : ℝ) (z : OrthogonalSum W W') : (c • z).fst = c • z.fst := rfl
@[simp] theorem orthogonalSum_snd_smul (c : ℝ) (z : OrthogonalSum W W') : (c • z).snd = c • z.snd := rfl
theorem orthogonalSum_ext {z z' : OrthogonalSum W W'} (h1 : z.fst = z'.fst) (h2 : z.snd = z'.snd) : z = z' := by
  rw [← orthogonalSumMk_fst_snd z, ← orthogonalSumMk_fst_snd z', h1, h2]
theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]
end

def deformationDomainTransition (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V :=
  orthogonalSumMk (P.positiveAction k u.fst) (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction k.2.2 u.snd.fst) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.snd.snd))

theorem positiveFieldCocycle_eq_deformationDomainTransition {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
    (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (u : DeformationDomainFiber r s V) : B.positiveFieldCocycle a b x u = deformationDomainTransition P (B.liftedTransition a b x) u := rfl

theorem positiveGaugeAction_eq_deformationDomainTransition {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.positiveGaugeAction g u = deformationDomainTransition P (1, 1, g) u := by
  simp [deformationDomainTransition, QuaternionicRepresentation.positiveGaugeAction, QuaternionicRepresentation.positiveAction, hP.quaternionMul_one]

end DeformationDomainOperators
end MonopoleEquations

namespace MonopoleEquations
namespace DeformationDomainOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem adjointAction_def (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl
theorem toGaugeAlgebra_fst_apply (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd_apply (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, imaginaryQuaternion]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd_apply]
theorem toGaugeAlgebra_ofGaugeAlgebra (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst_apply, ofGaugeAlgebra_inl, imCoords, imaginaryQuaternion] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd_apply, ofGaugeAlgebra_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_def, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem adjointAction_inl (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inl (a, k)) = ∑ l, conjImMatrix (g.1 a) k l * ξ (.inl (a, l)) := by
  rw [adjointAction_def, ofGaugeAlgebra_inl]
  fin_cases k <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, toGaugeAlgebra_fst_apply, imaginaryQuaternion] <;> ring
theorem adjointAction_inr (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inr b) = ‖g.2 b‖ ^ 2 * ξ (.inr b) := by
  rw [adjointAction_def, ofGaugeAlgebra_inr, Complex.sq_norm]
  simp [toGaugeAlgebra_snd_apply, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring

theorem couplingScale_adjointAction (c : GaugeFactor r s → ℝ) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.couplingScale c (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.couplingScale c ξ) := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · simp only [InfinitesimalGaugeAlgebra.couplingScale, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      adjointAction_inl, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp only [InfinitesimalGaugeAlgebra.couplingScale, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      adjointAction_inr, GaugeAlgebraBasisIndex.factor, Sum.map_inr, id]
    ring

theorem adjointAction_basisVector_inr_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = InfinitesimalGaugeAlgebra.basisVector (.inr b) := by
  have h1 : star g * g = 1 := Unitary.star_mul_self_of_mem hg
  ext α
  rcases α with ⟨a, k⟩ | b'
  · rw [adjointAction_inl]
    simp [InfinitesimalGaugeAlgebra.basisVector]
  · rw [adjointAction_inr]
    have h2 : (star g * g).2 b' = 1 := by rw [h1]; rfl
    have h3 : ‖g.2 b'‖ ^ 2 = 1 := by
      have : (starRingEnd ℂ) (g.2 b') * g.2 b' = 1 := h2
      rw [mul_comm, Complex.mul_conj] at this
      rw [Complex.sq_norm]; exact_mod_cast this
    rw [h3, one_mul]

theorem imaginaryQuaternion_conjImMatrix_mul (p : ℍ) (w : Fin 3 → ℝ) :
    imaginaryQuaternion (fun i => ∑ j, conjImMatrix p i j * w j) = p * imaginaryQuaternion w * star p := by
  ext <;> simp [imaginaryQuaternion, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three] <;> ring

theorem sum_conjImMatrix_mul_conjImMatrix (hK : ConjImMatrixKernelSign) {p : ℍ} (hp : ‖p‖ = 1) (j l : Fin 3) :
    ∑ i, conjImMatrix p i j * conjImMatrix p i l = if j = l then 1 else 0 := by
  have h := mul_eq_one_comm.1 (hK p hp).1
  have := congrFun (congrFun h j) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

section
variable {P : QuaternionicRepresentation r s V}
theorem hasFDerivAt_groupAction (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction g) g :=
  ((h.contDiff_groupAction.differentiable (by simp)) g).hasFDerivAt
theorem fderiv_groupAction_toGaugeAlgebra_mul (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.groupAction g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g) = P.infinitesimalAction ξ * P.groupAction g := by
  have h1 := (hasFDerivAt_groupAction h (1 * g)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => P.groupAction a * P.groupAction g) (Filter.Eventually.of_forall fun a => (h.groupAction_mul a g).symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip (P.groupAction g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (hasFDerivAt_groupAction h 1)
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e
theorem fderiv_groupAction_mul_toGaugeAlgebra (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ P.groupAction g (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = P.groupAction g * P.infinitesimalAction ξ := by
  have h1 := (hasFDerivAt_groupAction h (g * 1)).comp (1 : GaugeAmbientAlgebra r s)
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) g).hasFDerivAt
  have h1' := h1.congr_of_eventuallyEq
    (f₁ := fun a => P.groupAction g * P.groupAction a) (Filter.Eventually.of_forall fun a => (h.groupAction_mul g a).symm)
  have h2 := ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)) (P.groupAction g)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s)
    (hasFDerivAt_groupAction h 1)
  have e := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1'.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using e
theorem groupAction_mul_infinitesimalAction (h : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.groupAction g * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) * P.groupAction g := by
  rw [← fderiv_groupAction_mul_toGaugeAlgebra h, ← fderiv_groupAction_toGaugeAlgebra_mul h, toGaugeAlgebra_adjointAction, mul_assoc,
    Unitary.star_mul_self_of_mem hg, mul_one]
end

end DeformationDomainOperators
end MonopoleEquations
