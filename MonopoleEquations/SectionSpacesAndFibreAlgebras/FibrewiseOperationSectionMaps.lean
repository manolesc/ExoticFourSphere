import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorSections
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜) [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact LocalOperatorsExist]

theorem exists_section_one (hP : P.IsQuaternionicUnitary) : ∃ u : B.fibreAlgebraCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = FibreAlgebra.mk 1 1 1 1 := by
  obtain ⟨-, -, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine exists_section_of_isSmoothSection vA (f := fun _ _ => FibreAlgebra.mk 1 1 1 1) ⟨fun _ => contDiffOn_const, fun a b x hx => ?_⟩
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx, conjBySpinGauge_one_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)]
theorem exists_sectionBilinMap_mul (hP : P.IsQuaternionicUnitary) : ∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections, ∀ g h a, ∀ x ∈ 𝒜.chartTarget a,
    (Q g h).1 a x = (g.1 a x).mul (h.1 a x) := by
  obtain ⟨-, -, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine exists_sectionBilinMap_of_equivariant_bilinear vA vA vA ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).1 fun a b x hx v w => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx, fibreAlgebraCocycle_apply_eq_conj hP hx, fibreAlgebraCocycle_apply_eq_conj hP hx, conjBySpinGauge_mul hP (B.liftedTransition_mem_unitary a b x hx)]
theorem exists_sectionMap_star (hP : P.IsQuaternionicUnitary) : ∃ T : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections, ∀ g a, ∀ x ∈ 𝒜.chartTarget a,
    (T g).1 a x = (g.1 a x).star := by
  obtain ⟨-, -, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine exists_sectionMap_of_equivariant_linear vA vA ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.1 fun a b x hx v => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx, fibreAlgebraCocycle_apply_eq_conj hP hx, conjBySpinGauge_star hP]
theorem exists_sectionMap_infinitesimalToFibreAlgebra (hP : P.IsQuaternionicUnitary) : ∃ T : B.adjointCocycle.smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections, ∀ ξ a, ∀ x ∈ 𝒜.chartTarget a,
    (T ξ).1 a x = P.infinitesimalToFibreAlgebra (ξ.1 a x) := by
  obtain ⟨-, -, vL, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  refine exists_sectionMap_of_equivariant_linear vL vA h fun a b x hx v => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx, conjBySpinGauge_infinitesimalToFibreAlgebra hP (B.liftedTransition_mem_unitary a b x hx)]; rfl
theorem exists_sectionMap_ofGaugeAlgebra_gaugePart (hP : P.IsQuaternionicUnitary) : ∃ T : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections, ∀ g a, ∀ x ∈ 𝒜.chartTarget a,
    (T g).1 a x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g.1 a x).gaugePart := by
  obtain ⟨-, -, vL, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, -, -, -, ⟨L, hL⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  refine exists_sectionMap_of_equivariant_linear vA vL (f := fun w => InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart)
    ⟨InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L L, fun w => congrArg InfinitesimalGaugeAlgebra.ofGaugeAlgebra (hL w)⟩ fun a b x hx v => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx, ofGaugeAlgebra_gaugePart_conjBySpinGauge hP]; rfl
theorem exists_sectionBilinMap_actOnConfig (hP : P.IsQuaternionicUnitary) : ∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections, ∀ g u a, ∀ x ∈ 𝒜.chartTarget a,
    (Q g u).1 a x = (g.1 a x).actOnConfig (u.1 a x) := by
  obtain ⟨vX, -, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine exists_sectionBilinMap_of_equivariant_bilinear vA vX vX ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.1 fun a b x hx v w => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx]; exact actOnConfig_conjBySpinGauge hP (B.liftedTransition_mem_unitary a b x hx) v w
theorem exists_sectionBilinMap_actOnEquation [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary) : ∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections,
    ∀ g u a, ∀ x ∈ 𝒜.chartTarget a, (Q g u).1 a x = (g.1 a x).actOnEquation (u.1 a x) := by
  obtain ⟨-, vY, -, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  refine exists_sectionBilinMap_of_equivariant_bilinear vA vY vY ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.1 fun a b x hx v w => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx]; exact actOnEquation_conjBySpinGauge hP (B.liftedTransition_mem_unitary a b x hx) v w
theorem exists_sectionBilinMap_adjointPart (hP : P.IsQuaternionicUnitary) : ∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections, ∀ g u a, ∀ x ∈ 𝒜.chartTarget a,
    (Q g u).1 a x = (g.1 a x).adjointPart (u.1 a x) := by
  obtain ⟨-, -, vL, vA, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, ⟨L, hL⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  refine exists_sectionBilinMap_of_equivariant_bilinear vA vL vL (f := fun w u => w.adjointPart u) ⟨L, fun w u => by rw [hL]⟩ fun a b x hx v w => ?_
  rw [fibreAlgebraCocycle_apply_eq_conj hP hx]; exact adjointPart_conjBySpinGauge_adjointAction_apply hP (B.liftedTransition_mem_unitary a b x hx) v w
theorem exists_sectionBilinMap_tensorPairing (hP : P.IsQuaternionicUnitary) : ∃ Q : (B.cotangentTensorCocycle B.fibreAlgebraCocycle).smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections, ∀ τ g a,
    ∀ x ∈ 𝒜.chartTarget a, (Q τ g).1 a x = FibreAlgebra.negDerivMulStar (τ.1 a x) (g.1 a x) := by
  obtain ⟨vX, -, -, vA, vT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact exists_sectionBilinMap_of_equivariant_bilinear vT vA vX h fun a b x hx v w => negDerivMulStar_conjBySpinGauge hP (B.liftedTransition_mem_unitary a b x hx) (fibreAlgebraCocycle_apply_eq_conj hP hx) v w
theorem exists_sectionBilinMap_mul_infinitesimalToFibreAlgebra (hP : P.IsQuaternionicUnitary) : ∃ Q : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] (B.cotangentTensorCocycle B.fibreAlgebraCocycle).smoothSections, ∀ g u a,
    ∀ x ∈ 𝒜.chartTarget a, ∀ i, (Q g u).1 a x i = (g.1 a x).mul (P.infinitesimalToFibreAlgebra ((u.1 a x).fst i)) := by
  obtain ⟨vX, -, -, vA, vT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨⟨L, hL⟩, -, -, -, -, -, -, -, -, -, ⟨J, hJ⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨M, hM⟩ : ∃ M : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V, ∀ w ξ, M w ξ = w.mul (P.infinitesimalToFibreAlgebra ξ) :=
    ⟨L.bilinearComp (ContinuousLinearMap.id ℝ _) J, fun w ξ => by rw [← hL, ← hJ]; rfl⟩
  obtain ⟨Q, hQ⟩ := exists_sectionBilinMap_of_equivariant_bilinear vA vX vT (exists_bilinear_cotangentTensorMap M (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)) fun a b x hx v w =>
    cotangentTensorMap_naturality (spinAction (B.liftedTransition a b x)) (κ := InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2) (fun ξ => by
      rw [hM, hM, fibreAlgebraCocycle_apply_eq_conj hP hx, fibreAlgebraCocycle_apply_eq_conj hP hx, ← conjBySpinGauge_infinitesimalToFibreAlgebra hP (B.liftedTransition_mem_unitary a b x hx),
        conjBySpinGauge_mul hP (B.liftedTransition_mem_unitary a b x hx)]) w.fst
  exact ⟨Q, fun g u a x hx i => by rw [hQ g u a x hx, cotangentTensorMap_one_apply, hM]; rfl⟩
theorem exists_sectionBilinMap_infinitesimalToFibreAlgebra_mul (hP : P.IsQuaternionicUnitary) : ∃ Q : B.configCocycle.smoothSections →ₗ[ℝ] B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] (B.cotangentTensorCocycle B.fibreAlgebraCocycle).smoothSections, ∀ u g a,
    ∀ x ∈ 𝒜.chartTarget a, ∀ i, (Q u g).1 a x i = (P.infinitesimalToFibreAlgebra ((u.1 a x).fst i)).mul (g.1 a x) := by
  obtain ⟨vX, -, -, vA, vT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨⟨L, hL⟩, -, -, -, -, -, -, -, -, -, ⟨J, hJ⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨M, hM⟩ : ∃ M : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V, ∀ w ξ, M w ξ = (P.infinitesimalToFibreAlgebra ξ).mul w :=
    ⟨L.flip.bilinearComp (ContinuousLinearMap.id ℝ _) J, fun w ξ => by rw [← hL, ← hJ]; rfl⟩
  obtain ⟨Q, hQ⟩ := exists_sectionBilinMap_of_equivariant_bilinear vA vX vT (exists_bilinear_cotangentTensorMap M (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)) fun a b x hx v w =>
    cotangentTensorMap_naturality (spinAction (B.liftedTransition a b x)) (κ := InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2) (fun ξ => by
      rw [hM, hM, fibreAlgebraCocycle_apply_eq_conj hP hx, fibreAlgebraCocycle_apply_eq_conj hP hx, ← conjBySpinGauge_infinitesimalToFibreAlgebra hP (B.liftedTransition_mem_unitary a b x hx),
        conjBySpinGauge_mul hP (B.liftedTransition_mem_unitary a b x hx)]) w.fst
  exact ⟨Q.flip, fun u g a x hx i => by
    rw [LinearMap.flip_apply, hQ g u a x hx, cotangentTensorMap_one_apply, hM]; rfl⟩
theorem exists_sectionBilinMap_equationQuadraticPart [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact HasEquivariantBundleMaps] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (c : GaugeFactor r s → ℝ) : ∃ Q : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections, ∀ u v a, ∀ x ∈ 𝒜.chartTarget a,
    (Q u v).1 a x = P.equationQuadraticPart c (u.1 a x) (v.1 a x) := by
  obtain ⟨vX, vY, vL, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨L, -, hL⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  have h := (‹Fact HasEquivariantBundleMaps›.out M B.adjointCocycle hP vL).selfDualPart_isConstantBundleMap
  exact exists_sectionBilinMap_of_equivariant_bilinear vX vX vY ⟨L c, hL c⟩ fun a b x hx v w =>
    equationQuadraticPart_actOnConfig hP (B.liftedTransition_mem_unitary a b x hx) (fun T => congrArg (fun S => S T) (h a b x hx)) c v w
theorem exists_sectionBilinMap_gaugeFixingQuadraticPart [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) :
    ∃ Q : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections, ∀ u v a, ∀ x ∈ 𝒜.chartTarget a,
    (Q u v).1 a x = P.gaugeFixingQuadraticPart (u.1 a x) (v.1 a x) := by
  obtain ⟨vX, -, vL, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact exists_sectionBilinMap_of_equivariant_bilinear vX vX vL h fun a b x hx v w => gaugeFixingQuadraticPart_actOnConfig hP (B.liftedTransition_mem_unitary a b x hx) v w
end SpinGaugeOperatorTuple
end MonopoleEquations
