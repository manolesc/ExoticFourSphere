import MonopoleEquations.SectionSpacesAndFibreAlgebras.QuadraticPartSpinGaugeAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
section
variable {W R : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedRing R] [NormedAlgebra ℝ R]
def commutatorConnection (φ : W →L[ℝ] R) (ψ : R →L[ℝ] W) (J : RealFourSpace → Fin 4 → R) : Connection W := fun x i =>
  ψ ∘L (ContinuousLinearMap.mul ℝ R - (ContinuousLinearMap.mul ℝ R).flip) (J x i) ∘L φ
theorem commutatorConnection_apply (φ : W →L[ℝ] R) (ψ : R →L[ℝ] W) (J : RealFourSpace → Fin 4 → R) (x i w) :
    commutatorConnection φ ψ J x i w = ψ (J x i * φ w - φ w * J x i) := rfl
theorem contDiffOn_commutatorConnection (φ : W →L[ℝ] R) (ψ : R →L[ℝ] W) {J : RealFourSpace → Fin 4 → R} {U : Set RealFourSpace}
    (h : ∀ i, ContDiffOn ℝ ∞ (fun x => J x i) U) : ContDiffOn ℝ ∞ (commutatorConnection φ ψ J) U :=
  contDiffOn_pi.2 fun i => contDiffOn_const.clm_comp
    ((contDiffOn_const.clm_apply (h i)).clm_comp contDiffOn_const)
theorem commutatorConnection_pullback_apply (φ : W →L[ℝ] R) (ψ : R →L[ℝ] W) (J : RealFourSpace → Fin 4 → R) (f : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (x i w) :
    (commutatorConnection φ ψ J).pullback f O x i w = ψ ((∑ j, O x (EuclideanSpace.single i 1) j • J (f x) j) * φ w -
      φ w * ∑ j, O x (EuclideanSpace.single i 1) j • J (f x) j) := by
  simp only [Connection.pullback, sum_apply, smul_apply, commutatorConnection_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_sum, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]

theorem exists_sectionMap_covariantDeriv [Fact LocalOperatorsExist] [Fact NaturalUnderLocalIsometry] [FiniteDimensional ℝ W] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W}
    (hκ : κ.IsOrthogonalCocycle) (hT : (κ.cotangentTensor G).IsOrthogonalCocycle) {Γ : Fin 𝒜.numCharts → Connection W}
    (hs : ∀ a, ContDiffOn ℝ ∞ (Γ a) (𝒜.chartTarget a))
    (hp : ∀ a b, IsParallel (G.frame a) (𝒜.overlap a b) ((Γ b).pullback (𝒜.transition a b) (G.transitionRotation a b)) (Γ a) (κ a b)) :
    ∃ T : κ.smoothSections →ₗ[ℝ] (κ.cotangentTensor G).smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = covariantDeriv (G.frame a) (Γ a) (u.1 a) x := by
  refine ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ _ _ hT).2.2.1 (fun u a => covariantDeriv (G.frame a) (Γ a) (u a))
    (fun u => ⟨fun a => contDiffOn_covariantDeriv (G.frame_isSmoothOn a) (hs a) (u.2.1.1 a), fun a b x hx => ?_⟩)
    (fun u v a x hx => ?_) fun c u a x _ => ?_
  · exact ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (G.frame_isLocalIsometry a b) (hp a b) (hs b) (u.2.1.1 b) (u.2.1.2 a b) x hx).1
  · ext1 i
    exact covariantDerivAlong_add ((G.frame_isSmoothOn a).differentiableAt (u.2.1.1 a) hx) ((G.frame_isSmoothOn a).differentiableAt (v.2.1.1 a) hx) i
  · ext1 i
    exact covariantDerivAlong_const_smul c i
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem fibreAlgebraCocycle_apply_eq_conj [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] (hP : P.IsQuaternionicUnitary) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b)
    (w : FibreAlgebra r s V) : B.fibreAlgebraCocycle a b x w = conjBySpinGauge P (B.liftedTransition a b x) w :=
  (((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.2.2.2.2 a b x hx w).trans (mul_mul_star_actionOperatorTuple_eq_conj hP (B.liftedTransition a b x) w)

def connectionComponents (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) : FibreAlgebraOperatorTuple r s V :=
  (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i), adjointConnection A x i, P.positiveSpinorConnection e A x i, P.negativeSpinorConnection e A x i)

omit [MeasurableSpace X] [BorelSpace X] in
theorem contDiffOn_connectionComponents [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    (a : Fin 𝒜.numCharts) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => connectionComponents P (M.frame a) (A a) x i) (𝒜.chartTarget a) := by
  have h := (‹Fact HasSmoothOperations›.out M 0 hP :)
  exact (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn (contDiffOn_piLp_iff.1 (hA.smooth a) i)).prodMk
    ((contDiffOn_coeff ((h.adjointConnection_isMetricConnection hA).isMetricOn a).contDiffOn i).prodMk
      ((contDiffOn_coeff ((h.positiveSpinorConnection_isMetricConnection hA).isMetricOn a).contDiffOn i).prodMk
        (contDiffOn_coeff ((h.negativeSpinorConnection_isMetricConnection hA).isMetricOn a).contDiffOn i)))

omit [MeasurableSpace X] [BorelSpace X] in
theorem isParallel_transition_connectionComponents [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (fun x => actionOperatorTuple P (B.liftedTransition a b x)) (𝒜.overlap a b) ∧
    ∀ x ∈ 𝒜.overlap a b, ∀ i, (M.frame a).directionalDeriv i (fun x => actionOperatorTuple P (B.liftedTransition a b x)) x +
      connectionComponents P (M.frame a) (A a) x i * actionOperatorTuple P (B.liftedTransition a b x) = actionOperatorTuple P (B.liftedTransition a b x) *
        ∑ j, SpinGaugeMonoid.frameChange (B.liftedTransition a b) x (EuclideanSpace.single i 1) j • connectionComponents P (M.frame b) (A b) (𝒜.transition a b x) j := by
  have h := (‹Fact HasSmoothOperations›.out M 0 hP :)
  have hU := (M.isTransition a b).isLocalIsometry.source_smoothOn
  have p1 := (h.adjointConnection_isMetricConnection hA).isParallel_pullback a b
  have p2 := (h.positiveSpinorConnection_isMetricConnection hA).isParallel_pullback a b
  have p3 := (h.negativeSpinorConnection_isMetricConnection hA).isParallel_pullback a b
  have s0 : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) (𝒜.overlap a b) := (B.contDiffOn_liftedTransition a b).snd.snd
  refine ⟨s0.prodMk (p1.contDiffOn.prodMk (p2.contDiffOn.prodMk p3.contDiffOn)), fun x hx i => ?_⟩
  have e1 : (M.frame a).directionalDeriv i (fun x => actionOperatorTuple P (B.liftedTransition a b x)) x = ((M.frame a).directionalDeriv i (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) x,
      (M.frame a).directionalDeriv i (B.adjointCocycle a b) x, (M.frame a).directionalDeriv i (B.positiveActionCocycle a b) x, (M.frame a).directionalDeriv i (B.negativeActionCocycle a b) x) := by
    rw [← directionalDeriv_prodMk (hU.differentiableAt p2.contDiffOn hx) (hU.differentiableAt p3.contDiffOn hx),
      ← directionalDeriv_prodMk (hU.differentiableAt p1.contDiffOn hx) (hU.differentiableAt (p2.contDiffOn.prodMk p3.contDiffOn) hx),
      ← directionalDeriv_prodMk (hU.differentiableAt s0 hx) (hU.differentiableAt (p1.contDiffOn.prodMk (p2.contDiffOn.prodMk p3.contDiffOn)) hx)]
    rfl
  have e2 : ∑ j, SpinGaugeMonoid.frameChange (B.liftedTransition a b) x (EuclideanSpace.single i 1) j • connectionComponents P (M.frame b) (A b) (𝒜.transition a b x) j =
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackPotential (A b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i),
        (adjointConnection (A b)).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i,
        (P.positiveSpinorConnection (M.frame b) (A b)).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i,
        (P.negativeSpinorConnection (M.frame b) (A b)).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · rw [Prod.fst_sum, pullbackPotential, cotangentTensorMap_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    · rw [Prod.snd_sum, Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, Prod.snd_sum, Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]; rfl
  rw [e1, e2]
  refine Prod.ext ?_ (Prod.ext (p1.frameDeriv_add_comp_eq_comp x hx i) (Prod.ext (p2.frameDeriv_add_comp_eq_comp x hx i) (p3.frameDeriv_add_comp_eq_comp x hx i)))
  have e3 := directionalDeriv_add_gaugeTransform_mul (e := M.frame a) hU.isOpen s0 (fun y hy => snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b y hy))
    (pullbackPotential (A b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) hx i
  have e4 : gaugeTransform (M.frame a) (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) (pullbackPotential (A b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) x = A a x :=
    (hA.eq_transitionPotential a b x hx).symm
  rw [e4] at e3
  exact e3

theorem covariantDeriv_commutatorConnection_eq [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) {φ : FibreAlgebra r s V →L[ℝ] FibreAlgebraOperatorTuple r s V} {ψ : FibreAlgebraOperatorTuple r s V →L[ℝ] FibreAlgebra r s V}
    (hφ : ∀ w, φ w = toOperatorTuple w) (hψ : ∀ z, ψ z = ofOperatorTuple z) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V)
    (x : RealFourSpace) : covariantDeriv e (commutatorConnection φ ψ (connectionComponents P e A)) w x = P.fibreAlgebraCovariantDeriv e A w x := by
  ext1 i
  change e.directionalDeriv i w x + commutatorConnection φ ψ (connectionComponents P e A) x i (w x) =
    e.directionalDeriv i w x + ((ofOperatorTuple (connectionComponents P e A x i)).mul (w x) - (w x).mul (ofOperatorTuple (connectionComponents P e A x i)))
  rw [commutatorConnection_apply, mul_eq_ofOperatorTuple_mul, mul_eq_ofOperatorTuple_mul, toOperatorTuple_ofOperatorTuple hP, map_sub, hφ, hψ, hψ]

theorem exists_sectionMap_fibreAlgebraCovariantDeriv [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact LocalOperatorsExist] [Fact NaturalUnderLocalIsometry] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ T : B.fibreAlgebraCocycle.smoothSections →ₗ[ℝ] (B.cotangentTensorCocycle B.fibreAlgebraCocycle).smoothSections, ∀ g a, ∀ x ∈ 𝒜.chartTarget a,
      (T g).1 a x = P.fibreAlgebraCovariantDeriv (M.frame a) (A a) (g.1 a) x := by
  obtain ⟨φ, hφ⟩ := exists_continuousLinear_toOperatorTuple hP
  obtain ⟨ψ, hψ⟩ := exists_continuousLinearMap_ofOperatorTuple hP
  obtain ⟨-, ⟨S, hS⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨-, -, -, vA, vT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨T, hT⟩ := exists_sectionMap_covariantDeriv M.frameGeometry vA vT (Γ := fun a => commutatorConnection φ ψ (connectionComponents P (M.frame a) (A a)))
    (fun a => contDiffOn_commutatorConnection φ ψ (contDiffOn_connectionComponents hP M hA a)) (fun a b => by
      obtain ⟨k1, k2⟩ := isParallel_transition_connectionComponents hP M hA a b
      have hs : (fun x => actionOperatorTuple P (star (B.liftedTransition a b x))) = fun x => (φ ∘L S ∘L ψ) (actionOperatorTuple P (B.liftedTransition a b x)) := by
        funext x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hφ, hS, hψ, toOperatorTuple_star_actionOperatorTuple hP]
      refine isParallel_of_conj (M.isTransition a b).isLocalIsometry.source_smoothOn.isOpen φ ψ (Ks := fun x => actionOperatorTuple P (star (B.liftedTransition a b x)))
        (fun z => by rw [hφ, hψ, toOperatorTuple_ofOperatorTuple hP]) k1
        (hs ▸ (φ ∘L S ∘L ψ).contDiff.comp_contDiffOn k1)
        (fun x hx => actionOperatorTuple_mul_star_self hP (B.liftedTransition_mem_unitary a b x hx)) (fun x hx => actionOperatorTuple_star_mul_self hP (B.liftedTransition_mem_unitary a b x hx))
        (vA.contDiffOn a b) (fun x hx w => ?_) (fun x _ i w => commutatorConnection_apply _ _ _ _ _ _)
        (fun x _ i w => commutatorConnection_pullback_apply _ _ _ _ _ _ _ _) k2
      rw [fibreAlgebraCocycle_apply_eq_conj hP hx, hφ, hψ]; rfl)
  exact ⟨T, fun g a x hx => (hT g a x hx).trans (covariantDeriv_commutatorConnection_eq hP hφ hψ _ _ _ _)⟩
end SpinGaugeOperatorTuple
end MonopoleEquations
