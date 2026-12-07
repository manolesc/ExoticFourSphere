import MonopoleEquations.WeightedAnalysis.PointwiseCoefficientMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem exists_bilinear_of_isScaledDerivBounded_coeff [Fact ScaledDerivBoundedCalculus] {S A W W' : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (L : A →L[ℝ] W →L[ℝ] W') (G : S → ℂ → A)
    (hG : ∀ g, IsScaledDerivBounded 0 (G g)) (hadd : ∀ g h, ∀ z ∈ originComplement, G (g + h) z = G g z + G h z)
    (hsmul : ∀ (c : ℝ) g, ∀ z ∈ originComplement, G (c • g) z = c • G g z)
    (he : ∀ g, ∀ z ∈ originComplement, ∀ v, L (G g z) (σ v) = σ' (L (G g (-z)) v)) :
    ∃ Q : S →ₗ[ℝ] rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', ∀ g u, ∀ z ∈ originComplement, (Q g u).1 z = L (G g z) (u.1 z) := by
  refine exists_bilinearMap_rapidEquivariantSubmodule_eqOn (fun g u z => L (G g z) (u.1 z)) (fun g u => exists_rapidEquivariantSubmodule_eqOn_apply L (hG g) (he g) u)
    (fun a a' b z hz => ?_) (fun c a b z hz => ?_) (fun a b b' z hz => ?_) (fun c a b z hz => ?_)
  · rw [hadd a a' z hz, map_add, ContinuousLinearMap.add_apply]
  · rw [hsmul c a z hz, map_smul, ContinuousLinearMap.smul_apply]
  · simp only [Submodule.coe_add, Pi.add_apply, map_add]
  · simp only [Submodule.coe_smul, Pi.smul_apply, map_smul]

section
variable (D : CouplingPath) (hD : D.IsAdmissible) [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus]
include hD
theorem isScaledDerivBounded_fibreAlgebraFunction (g : D.FibreAlgebraSectionSpace) : IsScaledDerivBounded 0 (fibreAlgebraFunction g) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : TipParallelSectionProperties) D hD; exact (h g).1
theorem fibreAlgebraFunction_eq_fibreNegationSymmetry_neg (g : D.FibreAlgebraSectionSpace) : ∀ z ∈ originComplement, fibreAlgebraFunction g z = fibreNegationSymmetry (fibreAlgebraFunction g (-z)) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : TipParallelSectionProperties) D hD; exact (h g).2.1
theorem fibreAlgebraFunction_add (g h : D.FibreAlgebraSectionSpace) (z : ℂ) : fibreAlgebraFunction (g + h) z = fibreAlgebraFunction g z + fibreAlgebraFunction h z := by
  obtain ⟨-, -, -, -, -, -, -, H, -⟩ := (Fact.out : TipParallelSectionProperties) D hD; exact (H g h 0 z).1
theorem fibreAlgebraFunction_smul (c : ℝ) (g : D.FibreAlgebraSectionSpace) (z : ℂ) : fibreAlgebraFunction (c • g) z = c • fibreAlgebraFunction g z := by
  obtain ⟨-, -, -, -, -, -, -, H, -⟩ := (Fact.out : TipParallelSectionProperties) D hD; exact (H g g c z).2
theorem isScaledDerivBounded_fibreAlgebraFunction_prod_scalarPart (g : D.FibreAlgebraSectionSpace) : IsScaledDerivBounded 0 fun z => (fibreAlgebraFunction g z, scalarPart g) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ModelFibreAlgebra ℝ ℝ
  exact h7 0 (fibreAlgebraFunction g) (fun _ => scalarPart g) (isScaledDerivBounded_fibreAlgebraFunction D hD g) (((Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ).1 (scalarPart g))
end
theorem scalarPart_add {D : CouplingPath} (g h : D.FibreAlgebraSectionSpace) : scalarPart (g + h) = scalarPart g + scalarPart h := rfl
theorem scalarPart_smul {D : CouplingPath} (c : ℝ) (g : D.FibreAlgebraSectionSpace) : scalarPart (c • g) = c * scalarPart g := rfl

variable (D : CouplingPath) (hD : D.IsAdmissible) [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties]
include hD

theorem exists_fieldRepresentation_bilinear : ∃ ρX : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry, ∀ g u, ∀ z ∈ originComplement, (ρX g u).1 z = (fibreAlgebraFunction g z).actOnConfig (u.1 z) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_actOnConfig
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := fieldNegationSymmetry) (σ' := fieldNegationSymmetry) L (fun g => fibreAlgebraFunction g) (isScaledDerivBounded_fibreAlgebraFunction D hD)
    (fun g h z _ => fibreAlgebraFunction_add D hD g h z) (fun c g z _ => fibreAlgebraFunction_smul D hD c g z)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, actOnConfig_fibreNegationSymmetry])
  exact ⟨Q, fun g u z hz => by rw [hQ g u z hz, hL]⟩

theorem exists_equationRepresentation_bilinear : ∃ ρY : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry, ∀ g u, ∀ z ∈ originComplement, (ρY g u).1 z = (fibreAlgebraFunction g z).actOnEquation (u.1 z) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_actOnEquation
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := equationNegationSymmetry) (σ' := equationNegationSymmetry) L (fun g => fibreAlgebraFunction g) (isScaledDerivBounded_fibreAlgebraFunction D hD)
    (fun g h z _ => fibreAlgebraFunction_add D hD g h z) (fun c g z _ => fibreAlgebraFunction_smul D hD c g z)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, actOnEquation_fibreNegationSymmetry])
  exact ⟨Q, fun g u z hz => by rw [hQ g u z hz, hL]⟩

theorem exists_gaugeAdjoint_bilinear : ∃ ρM : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ g u, ∀ z ∈ originComplement, (ρM g u).1 z = (fibreAlgebraFunction g z).adjointPart (u.1 z) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_adjointPart
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := gaugeNegationSymmetry) (σ' := gaugeNegationSymmetry) L (fun g => fibreAlgebraFunction g) (isScaledDerivBounded_fibreAlgebraFunction D hD)
    (fun g h z _ => fibreAlgebraFunction_add D hD g h z) (fun c g z _ => fibreAlgebraFunction_smul D hD c g z)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, adjointPart_fibreNegationSymmetry])
  exact ⟨Q, fun g u z hz => by rw [hQ g u z hz, hL]⟩

theorem exists_tensorFieldPairing_bilinear : ∃ b : rapidEquivariantSubmodule fibreTensorNegationSymmetry →ₗ[ℝ] D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry, ∀ τ g, ∀ z ∈ originComplement, (b τ g).1 z =
    mkField (fun i => -InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((τ.1 z).fst i).gaugePart * Star.star (gaugeTransformation g z)))) (scalarPart g • (τ.1 z).snd) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_pointwiseContraction D.invSqrtTwiceCoupling
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := fibreTensorNegationSymmetry) (σ' := fieldNegationSymmetry) L (fun g z => (fibreAlgebraFunction g z, scalarPart g)) (isScaledDerivBounded_fibreAlgebraFunction_prod_scalarPart D hD)
    (fun g h z _ => by rw [fibreAlgebraFunction_add D hD, scalarPart_add]; rfl) (fun c g z _ => by rw [fibreAlgebraFunction_smul D hD, scalarPart_smul]; rfl)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, pointwiseContraction_negationSymmetry])
  exact ⟨Q.flip, fun τ g z hz => by rw [LinearMap.flip_apply, hQ g τ z hz, hL]; rfl⟩

theorem exists_fibreAlgebraMulLeft_bilinear : ∃ r : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fibreTensorNegationSymmetry, ∀ g u, ∀ z ∈ originComplement, (r g u).1 z =
    WithLp.toLp 2 (WithLp.toLp 2 fun i => (fibreAlgebraFunction g z).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst i))),
      -(fibreAlgebraFunction g z).positivePart (u.1 z).snd) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_pointwiseRightMul D.sqrtTwiceCoupling
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := fieldNegationSymmetry) (σ' := fibreTensorNegationSymmetry) L (fun g => fibreAlgebraFunction g) (isScaledDerivBounded_fibreAlgebraFunction D hD)
    (fun g h z _ => fibreAlgebraFunction_add D hD g h z) (fun c g z _ => fibreAlgebraFunction_smul D hD c g z)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, pointwiseRightMul_negationSymmetry])
  exact ⟨Q, fun g u z hz => by rw [hQ g u z hz, hL]; rfl⟩

theorem exists_fibreAlgebraMulRight_bilinear : ∃ l : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fibreTensorNegationSymmetry, ∀ u g, ∀ z ∈ originComplement, (l u g).1 z =
    WithLp.toLp 2 (WithLp.toLp 2 fun i => (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst i))).mul (fibreAlgebraFunction g z),
      -(scalarPart g • (u.1 z).snd)) := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_pointwiseLeftMul D.sqrtTwiceCoupling
  obtain ⟨Q, hQ⟩ := exists_bilinear_of_isScaledDerivBounded_coeff (σ := fieldNegationSymmetry) (σ' := fibreTensorNegationSymmetry) L (fun g z => (fibreAlgebraFunction g z, scalarPart g)) (isScaledDerivBounded_fibreAlgebraFunction_prod_scalarPart D hD)
    (fun g h z _ => by rw [fibreAlgebraFunction_add D hD, scalarPart_add]; rfl) (fun c g z _ => by rw [fibreAlgebraFunction_smul D hD, scalarPart_smul]; rfl)
    (fun g z hz v => by rw [hL, hL, fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D hD g z hz, pointwiseLeftMul_negationSymmetry])
  exact ⟨Q.flip, fun u g z hz => by rw [LinearMap.flip_apply, hQ g u z hz, hL]; rfl⟩

end MonopoleEquations.EquationCoefficientMaps
