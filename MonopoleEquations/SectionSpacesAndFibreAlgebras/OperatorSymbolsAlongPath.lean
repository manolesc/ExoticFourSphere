import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConnectionCoefficientsAlongPath
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace OperatorCoefficientsAlongPath

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def covDerivSymbol (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] W) →L[ℝ] CotangentTensor W :=
  piLpCLM fun i => ContinuousLinearMap.apply ℝ W (e.basisVector i x)
def cotangentTensorSingle (i : Fin 4) : W →L[ℝ] CotangentTensor W := piLpCLM fun k => if k = i then ContinuousLinearMap.id ℝ W else 0
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev FibreAlgebraComponents (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V)

def connectionFibreElement (Lmk : FibreAlgebraComponents r s V →L[ℝ] FibreAlgebra r s V) (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace)
    (i : Fin 4) : FibreAlgebra r s V :=
  Lmk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i), adjointConnection A x i, P.positiveSpinorConnection e A x i, P.negativeSpinorConnection e A x i)
def connectionCommutator (Lm : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (Lmk : FibreAlgebraComponents r s V →L[ℝ] FibreAlgebra r s V)
    (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : FibreAlgebra r s V →L[ℝ] CotangentTensor (FibreAlgebra r s V) :=
  piLpCLM fun i => Lm (connectionFibreElement Lmk P e A x i) - Lm.flip (connectionFibreElement Lmk P e A x i)
def linearizedEquationSymbol (P : QuaternionicRepresentation r s V) (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] ConfigurationFibre r s V) →L[ℝ] EquationFibre r s V :=
  orthogonalSumProd (∑ i, (orthogonalSumSnd _ _ ∘L codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) ∘L ContinuousLinearMap.apply ℝ _ (e.basisVector i x))
    (∑ i, (P.symbol i ∘L orthogonalSumSnd _ _) ∘L ContinuousLinearMap.apply ℝ _ (e.basisVector i x))
def linearizedEquationZerothOrder (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ConfigurationFibre r s V →L[ℝ] EquationFibre r s V :=
  orthogonalSumProd (∑ i, orthogonalSumSnd _ _ ∘L codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L ((adjointConnection A).cotangentTensor e x i) ∘L orthogonalSumFst _ _)
    (∑ i, P.symbol i ∘L P.positiveSpinorConnection e A x i ∘L orthogonalSumSnd _ _)
def gaugeCodiffSymbol (e : Frame) (x : RealFourSpace) : (RealFourSpace →L[ℝ] ConfigurationFibre r s V) →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ i, (orthogonalSumFst _ _ ∘L codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) ∘L ContinuousLinearMap.apply ℝ _ (e.basisVector i x)
def gaugeCodiffZerothOrder (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ConfigurationFibre r s V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ i, orthogonalSumFst _ _ ∘L codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L ((adjointConnection A).cotangentTensor e x i) ∘L orthogonalSumFst _ _

section
variable {U : Set RealFourSpace} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem contDiffOn_orthogonalSumProd {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ × RealFourSpace → Z →L[ℝ] W}
    {g : ℝ × RealFourSpace → Z →L[ℝ] W'} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z => orthogonalSumProd (f z) (g z)) (univ ×ˢ U) := by
  have : (fun z => orthogonalSumProd (f z) (g z)) = fun z => orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L f z +
      orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L g z := funext fun z => QuaternionicConnectionTensor.orthogonalSumProd_eq_add_comp _ _
  rw [this]
  exact (contDiffOn_const.clm_comp hf).add (contDiffOn_const.clm_comp hg)

variable {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible) {Ap : ℝ → GaugePotential r s}
  (hA : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2) (univ ×ˢ U))
include he

theorem contDiffOn_covDerivSymbol : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (covDerivSymbol (e z.1) z.2 : (RealFourSpace →L[ℝ] W) →L[ℝ] CotangentTensor W))
    (univ ×ˢ U) :=
  contDiffOn_piLpCLM fun i => contDiffOn_const.clm_apply (contDiffOn_frameVec he i)

include hA in
theorem contDiffOn_adjointConnection (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => adjointConnection (Ap z.1) z.2 i) (univ ×ˢ U) :=
  contDiffOn_const.clm_apply (contDiffOn_piLp_iff.mp hA i)

include hU hinv hA in
theorem contDiffOn_positiveSpinorConnection (P : QuaternionicRepresentation r s V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => P.positiveSpinorConnection (e z.1) (Ap z.1) z.2 i) (univ ×ˢ U) :=
  (contDiffOn_const.clm_apply (contDiffOn_selfDualConnectionForm hU he hinv i)).add
    (contDiffOn_const.clm_apply (contDiffOn_piLp_iff.mp hA i))

include hU hinv hA in
theorem contDiffOn_negativeSpinorConnection (P : QuaternionicRepresentation r s V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => P.negativeSpinorConnection (e z.1) (Ap z.1) z.2 i) (univ ×ˢ U) :=
  (contDiffOn_const.clm_apply (contDiffOn_antiSelfDualConnectionForm hU he hinv i)).add
    (contDiffOn_const.clm_apply (contDiffOn_piLp_iff.mp hA i))

include hU hinv hA in
theorem contDiffOn_connectionCommutator (Lm : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (Lmk : FibreAlgebraComponents r s V →L[ℝ] FibreAlgebra r s V)
    (P : QuaternionicRepresentation r s V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => connectionCommutator Lm Lmk P (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  have hJ : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => connectionFibreElement Lmk P (e z.1) (Ap z.1) z.2 i) (univ ×ˢ U) :=
    fun i => contDiffOn_const.clm_apply
      ((contDiffOn_const.clm_apply (contDiffOn_piLp_iff.mp hA i)).prodMk ((contDiffOn_adjointConnection he hA i).prodMk
        ((contDiffOn_positiveSpinorConnection hU he hinv hA P i).prodMk (contDiffOn_negativeSpinorConnection hU he hinv hA P i))))
  exact contDiffOn_piLpCLM fun i => (contDiffOn_const.clm_apply (hJ i)).sub (contDiffOn_const.clm_apply (hJ i))

theorem contDiffOn_linearizedEquationSymbol (P : QuaternionicRepresentation r s V) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => linearizedEquationSymbol P (e z.1) z.2) (univ ×ˢ U) := by
  unfold linearizedEquationSymbol
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))
    (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i)))

theorem contDiffOn_gaugeCodiffSymbol : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (gaugeCodiffSymbol (e z.1) z.2 : (RealFourSpace →L[ℝ] ConfigurationFibre r s V) →L[ℝ] InfinitesimalGaugeAlgebra r s))
    (univ ×ˢ U) := by
  unfold gaugeCodiffSymbol
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_apply (contDiffOn_frameVec he i))

include hU hinv hA in
theorem contDiffOn_linearizedEquationPotentialTerm (P : QuaternionicRepresentation r s V) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => linearizedEquationZerothOrder P (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  have hT := contDiffOn_connection_cotangentTensor (Γ := fun t => adjointConnection (Ap t)) hU he hinv (contDiffOn_adjointConnection he hA)
  unfold linearizedEquationZerothOrder
  exact contDiffOn_orthogonalSumProd (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
      ((hT i).clm_comp contDiffOn_const)))
    (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp
      ((contDiffOn_positiveSpinorConnection hU he hinv hA P i).clm_comp contDiffOn_const))

include hU hinv hA in
theorem contDiffOn_gaugeCodiffPotentialTerm : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
    (gaugeCodiffZerothOrder (e z.1) (Ap z.1) z.2 : ConfigurationFibre r s V →L[ℝ] InfinitesimalGaugeAlgebra r s)) (univ ×ˢ U) := by
  have hT := contDiffOn_connection_cotangentTensor (Γ := fun t => adjointConnection (Ap t)) hU he hinv (contDiffOn_adjointConnection he hA)
  unfold gaugeCodiffZerothOrder
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
      ((hT i).clm_comp contDiffOn_const))
end

end OperatorCoefficientsAlongPath
end MonopoleEquations
