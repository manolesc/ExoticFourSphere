import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordInvariance
open PlanarFieldEquations

def FactorsThroughComplexCoord {A : Type} (F : RealFourSpace → A) : Prop := ∀ x y, planeComplexCoord x = planeComplexCoord y → F x = F y

theorem complexCoord_add (x y : RealFourSpace) : planeComplexCoord (x + y) = planeComplexCoord x + planeComplexCoord y := by
  apply Complex.ext <;> simp [planeComplexCoord]
theorem complexCoord_sub (x y : RealFourSpace) : planeComplexCoord (x - y) = planeComplexCoord x - planeComplexCoord y := by
  apply Complex.ext <;> simp [planeComplexCoord]
theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem factorsThroughComplexCoord_fderiv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : RealFourSpace → A}
    (hF : FactorsThroughComplexCoord F) : FactorsThroughComplexCoord (fderiv ℝ F) := by
  intro x y h
  have hw : ∀ z, F (z + (y - x)) = F z := fun z =>
    hF _ _ (by rw [complexCoord_add, complexCoord_sub, h, sub_self, add_zero])
  have hf : (fun z => F (z + (y - x))) = F := funext hw
  calc fderiv ℝ F x = fderiv ℝ (fun z => F (z + (y - x))) x := by rw [hf]
    _ = fderiv ℝ F (x + (y - x)) := fderiv_comp_add_right _
    _ = fderiv ℝ F y := by rw [add_sub_cancel]

theorem factorsThroughComplexCoord_comp {A B : Type} {F : RealFourSpace → A} (hF : FactorsThroughComplexCoord F) (g : A → B) : FactorsThroughComplexCoord (fun x => g (F x)) :=
  fun x y h => by simp only [hF x y h]

theorem factorsThroughComplexCoord_comp_complexCoord {A : Type} (f : ℂ → A) : FactorsThroughComplexCoord (fun x => f (planeComplexCoord x)) :=
  fun x y h => by simp only [h]

theorem factorsThroughComplexCoord_orthonormalFrame (m : WarpedMetric) : FactorsThroughComplexCoord m.orthonormalFrame := fun x y h => by simp only [WarpedMetric.orthonormalFrame, h]

section
variable {e : Frame} (he : FactorsThroughComplexCoord e)
include he

theorem factorsThroughComplexCoord_basisVector (i : Fin 4) : FactorsThroughComplexCoord (e.basisVector i) := fun x y h => by
  simp only [Frame.basisVector, he x y h]

theorem factorsThroughComplexCoord_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} (hf : FactorsThroughComplexCoord f)
    (i : Fin 4) : FactorsThroughComplexCoord (e.directionalDeriv i f) := fun x y h => by
  simp only [Frame.directionalDeriv, factorsThroughComplexCoord_fderiv hf x y h, factorsThroughComplexCoord_basisVector he i x y h]

theorem factorsThroughComplexCoord_coframe : FactorsThroughComplexCoord e.coframe := fun x y h => by simp only [Frame.coframe, he x y h]

omit he in
theorem factorsThroughComplexCoord_vectorFieldBracket {V W : RealFourSpace → RealFourSpace} (hV : FactorsThroughComplexCoord V) (hW : FactorsThroughComplexCoord W) :
    FactorsThroughComplexCoord (VectorField.lieBracket ℝ V W) := fun x y h => by
  simp only [VectorField.lieBracket, factorsThroughComplexCoord_fderiv hV x y h, factorsThroughComplexCoord_fderiv hW x y h, hV x y h, hW x y h]

theorem factorsThroughComplexCoord_structureCoeff (i j k : Fin 4) : FactorsThroughComplexCoord (e.structureCoeff i j k) := fun x y h => by
  simp only [Frame.structureCoeff, factorsThroughComplexCoord_coframe he x y h, factorsThroughComplexCoord_vectorFieldBracket (factorsThroughComplexCoord_basisVector he i) (factorsThroughComplexCoord_basisVector he j) x y h]

theorem factorsThroughComplexCoord_connectionCoeff (i j k : Fin 4) : FactorsThroughComplexCoord (e.connectionCoeff i j k) := fun x y h => by
  simp only [Frame.connectionCoeff, factorsThroughComplexCoord_structureCoeff he i j k x y h, factorsThroughComplexCoord_structureCoeff he i k j x y h, factorsThroughComplexCoord_structureCoeff he j k i x y h]

theorem factorsThroughComplexCoord_selfDualConnectionForm : FactorsThroughComplexCoord e.selfDualConnectionForm := fun x y h => by
  funext i
  have hl : ∀ i j k, e.connectionCoeff i j k x = e.connectionCoeff i j k y := fun i j k => factorsThroughComplexCoord_connectionCoeff he i j k x y h
  simp only [Frame.selfDualConnectionForm, hl]

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
variable {e : Frame} (he : FactorsThroughComplexCoord e)
include he

theorem factorsThroughComplexCoord_cotangentTensor {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) : FactorsThroughComplexCoord (Γ.cotangentTensor e) := fun x y h => by
  funext i
  have hl : ∀ i j k, e.connectionCoeff i j k x = e.connectionCoeff i j k y := fun i j k => factorsThroughComplexCoord_connectionCoeff he i j k x y h
  simp only [Connection.cotangentTensor, hl, hΓ x y h]

theorem factorsThroughComplexCoord_covariantDerivAlong {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) {u : RealFourSpace → W} (hu : FactorsThroughComplexCoord u) (i : Fin 4) :
    FactorsThroughComplexCoord (covariantDerivAlong e Γ i u) := fun x y h => by
  simp only [covariantDerivAlong, factorsThroughComplexCoord_directionalDeriv he hu i x y h, hΓ x y h, hu x y h]

theorem factorsThroughComplexCoord_covariantDeriv {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) {u : RealFourSpace → W} (hu : FactorsThroughComplexCoord u) : FactorsThroughComplexCoord (covariantDeriv e Γ u) :=
  fun x y h => by
  have hc : ∀ i, covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ i u y := fun i => factorsThroughComplexCoord_covariantDerivAlong he hΓ hu i x y h
  simp only [covariantDeriv, hc]

theorem factorsThroughComplexCoord_firstOrderOperator {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) (γ : Fin 4 → (W →L[ℝ] W')) {u : RealFourSpace → W} (hu : FactorsThroughComplexCoord u) :
    FactorsThroughComplexCoord (covariantFirstOrderOperator e Γ γ u) := fun x y h => by
  have hc : ∀ i, covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ i u y := fun i => factorsThroughComplexCoord_covariantDerivAlong he hΓ hu i x y h
  simp only [covariantFirstOrderOperator, hc]

theorem factorsThroughComplexCoord_codiffSelfDualOperator {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) {a : RealFourSpace → CotangentTensor W} (ha : FactorsThroughComplexCoord a) : FactorsThroughComplexCoord (codiffSelfDualOperator e Γ a) :=
  factorsThroughComplexCoord_firstOrderOperator he (factorsThroughComplexCoord_cotangentTensor he hΓ) _ ha

theorem factorsThroughComplexCoord_curvature {Γ : Connection W} (hΓ : FactorsThroughComplexCoord Γ) : FactorsThroughComplexCoord (curvature e Γ) := fun x y h => by
  funext i j
  have hd : ∀ i j, e.directionalDeriv i (fun y => Γ y j) x = e.directionalDeriv i (fun y => Γ y j) y := fun i j =>
    factorsThroughComplexCoord_directionalDeriv he (f := fun y => Γ y j) (factorsThroughComplexCoord_comp hΓ (fun a => a j)) i x y h
  have hc : ∀ i j k, e.structureCoeff i j k x = e.structureCoeff i j k y := fun i j k => factorsThroughComplexCoord_structureCoeff he i j k x y h
  simp only [curvature, hd, hc, hΓ x y h]

theorem factorsThroughComplexCoord_scalarCurvature : FactorsThroughComplexCoord e.scalarCurvature := fun x y h => by
  have hT : FactorsThroughComplexCoord e.torsionFreeMetricConnection := factorsThroughComplexCoord_cotangentTensor he (Γ := (0 : Connection ℝ)) (fun _ _ _ => rfl)
  have hr : ∀ i j k l, e.curvatureTensor x i j k l = e.curvatureTensor y i j k l := fun i j k l => by
    simp only [Frame.curvatureTensor, factorsThroughComplexCoord_curvature he hT x y h]
  simp only [Frame.scalarCurvature, Frame.contractedCurvature, hr]

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {e : Frame} (he : FactorsThroughComplexCoord e) {A : GaugePotential r s} (hA : FactorsThroughComplexCoord A)
include he hA

omit he in
theorem factorsThroughComplexCoord_adjointConnection : FactorsThroughComplexCoord (adjointConnection A) := fun x y h => by
  funext i; simp only [adjointConnection, hA x y h]

theorem factorsThroughComplexCoord_positiveSpinorConnection (P : QuaternionicRepresentation r s V) : FactorsThroughComplexCoord (P.positiveSpinorConnection e A) := fun x y h => by
  funext i; simp only [QuaternionicRepresentation.positiveSpinorConnection, factorsThroughComplexCoord_selfDualConnectionForm he x y h, hA x y h]

theorem factorsThroughComplexCoord_fieldStrength : FactorsThroughComplexCoord (fieldStrength e A) := fun x y h => by
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e.directionalDeriv i (fun y => A y j) y := fun i j =>
    factorsThroughComplexCoord_directionalDeriv he (f := fun y => A y j) (factorsThroughComplexCoord_comp hA (fun a => a j)) i x y h
  have hc : ∀ i j k, e.structureCoeff i j k x = e.structureCoeff i j k y := fun i j k => factorsThroughComplexCoord_structureCoeff he i j k x y h
  simp only [fieldStrength, hd, hc, hA x y h]

theorem factorsThroughComplexCoord_chiralOperator (P : QuaternionicRepresentation r s V) {Φ : RealFourSpace → V} (hΦ : FactorsThroughComplexCoord Φ) : FactorsThroughComplexCoord (P.chiralOperator e A Φ) :=
  factorsThroughComplexCoord_firstOrderOperator he (factorsThroughComplexCoord_positiveSpinorConnection he hA P) _ hΦ

theorem factorsThroughComplexCoord_curvatureResidual (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) {Φ : RealFourSpace → V} (hΦ : FactorsThroughComplexCoord Φ) :
    FactorsThroughComplexCoord (P.curvatureResidual t e A Φ) := fun x y h => by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, factorsThroughComplexCoord_fieldStrength he hA x y h, hΦ x y h]

theorem factorsThroughComplexCoord_gaugeTransform {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : FactorsThroughComplexCoord g) : FactorsThroughComplexCoord (gaugeTransform e g A) := fun x y h => by
  have hd : ∀ i, e.directionalDeriv i g x = e.directionalDeriv i g y := fun i => factorsThroughComplexCoord_directionalDeriv he hg i x y h
  simp only [gaugeTransform, hd, hg x y h, hA x y h]

end

theorem factorsThroughComplexCoord_liftedPotential (c : ℂ → FieldSpace) : FactorsThroughComplexCoord (liftedPotential c) := fun x y h => by simp only [liftedPotential, h]
theorem factorsThroughComplexCoord_liftedSpinor (c : ℂ → FieldSpace) : FactorsThroughComplexCoord (liftedSpinor c) := fun x y h => by simp only [liftedSpinor, h]

theorem apply_eq_apply_complexEmbedding_complexCoord {A : Type} {F : RealFourSpace → A} (hF : FactorsThroughComplexCoord F) (x : RealFourSpace) : F x = F (complexEmbedding (planeComplexCoord x)) :=
  hF _ _ (complexCoord_complexEmbedding _).symm

end ComplexCoordInvariance
open ComplexCoordInvariance

theorem invariantUnderFiberTranslations : InvariantUnderFiberTranslations := by
  intro m t c v f x
  have hw := factorsThroughComplexCoord_orthonormalFrame m
  have hA := factorsThroughComplexCoord_liftedPotential c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_curvatureResidual hw hA bifundamentalDoubletFirstRep t (factorsThroughComplexCoord_liftedSpinor c)) x
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_chiralOperator hw hA bifundamentalDoubletFirstRep (factorsThroughComplexCoord_liftedSpinor c)) x
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_fieldStrength hw hA) x
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_covariantDeriv hw (factorsThroughComplexCoord_positiveSpinorConnection hw hA bifundamentalDoubletFirstRep) (factorsThroughComplexCoord_comp_complexCoord f)) x
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_chiralOperator hw hA bifundamentalDoubletFirstRep (factorsThroughComplexCoord_comp_complexCoord f)) x
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_codiffSelfDualOperator hw (factorsThroughComplexCoord_adjointConnection hA) (factorsThroughComplexCoord_liftedPotential v)) x
  · intro g
    funext y
    exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_gaugeTransform hw hA (factorsThroughComplexCoord_comp_complexCoord g)) y
  · exact apply_eq_apply_complexEmbedding_complexCoord (factorsThroughComplexCoord_scalarCurvature hw) x

instance instFactInvariantUnderFiberTranslations : Fact InvariantUnderFiberTranslations := ⟨invariantUnderFiberTranslations⟩

end MonopoleEquations
