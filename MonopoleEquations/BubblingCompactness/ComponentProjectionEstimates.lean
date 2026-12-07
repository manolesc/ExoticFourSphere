import MonopoleEquations.BubblingCompactness.WeightedBoundCalculus
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalCurvatureEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} {F : FramedScaleFamily ι} {A : ι → GaugePotential r s} {P : QuaternionicRepresentation r s V}

theorem hasWeight_scaledMomentMap [Fact HasWeightLinearityRules] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] (hP : P.IsQuaternionicUnitary)
    (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame)
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) {Φ : ι → RealFourSpace → V}
    (hΦ : F.HasWeight (fun n => associatedConnection P.infinitesimalAction (A n)) Φ 1 1) {nb : ℕ} {π : Fin nb → V →L[ℝ] V}
    (hπ : ∀ β, P.IsEquivariantProjection (π β)) {α : ι → Fin nb → ℝ} {τ : ι → GaugeFactor r s → ℝ} {C C' : ℝ}
    (hα : ∀ n β, |α n β| ≤ C) (hτ : ∀ n f, |τ n f| ≤ C') (a : Fin 3) :
    F.HasWeight (fun n => adjointConnection (A n))
      (fun n x => P.scaledMomentMap (τ n) ((∑ β, α n β • π β) (Φ n x)) (Φ n x) a) 2 1 := by
  have hL := (Fact.out : RepresentationBracketIdentities) r s V P hP
  have had : ∀ n, ContDiffOn ℝ ∞ (adjointConnection (A n)) (F.domain n) := fun n => contDiffOn_associatedConnection InfinitesimalGaugeAlgebra.bracket (hA n)
  have hw : F.HasWeight (fun n => associatedConnection P.infinitesimalAction (A n)) (fun n x => ∑ β, α n β • π β (Φ n x)) 1 1 :=
    hasWeight_sum hΦ.contDiffOn_connection fun β => hasWeight_bounded_smul h1 hF (fun n => hα n β)
      (hasWeight_map (π β) hΦ.contDiffOn_connection (fun n x i v => infinitesimalAction_comm_of_isEquivariantProjection hP (hπ β) _ v) hΦ)
  have hB : ∀ f : GaugeFactor r s, F.HasWeight (fun n => adjointConnection (A n)) (fun n x => InfinitesimalGaugeAlgebra.couplingScale (Pi.single f 1)
      (P.polarizedMomentMap a (∑ β, α n β • π β (Φ n x)) (Φ n x))) 2 1 := fun f =>
    (Fact.out : HasWeightBilinearRule) ι V V (InfinitesimalGaugeAlgebra r s) F _ _ _
      (ContinuousLinearMap.compL ℝ V _ _ (InfinitesimalGaugeAlgebra.couplingScale (Pi.single f 1)) ∘L P.polarizedMomentMap a) had
      (fun n x i u v => hL.bracket_scaledMomentMap (Pi.single f 1) (A n x i) u v a) _ _ 1 1 1 hw hΦ
  refine hasWeight_congr (hasWeight_sum had fun f => hasWeight_bounded_smul h1 hF (fun n => hτ n f) (hB f)) fun n x _ => ?_
  rw [← scale_eq_sum_smul_scale_single]
  simp [QuaternionicRepresentation.scaledMomentMap]

theorem adjointChiralCodiffOperator_deformationOperator_mk (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) :
    P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A fun y => orthogonalSumMk (Φ y) 0) x = orthogonalSumMk (P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x) 0 := by
  have h0 : QuaternionicRepresentation.codiffSelfDualAdjoint e A (fun _ => 0) = fun _ => 0 := by
    funext y
    simp [QuaternionicRepresentation.codiffSelfDualAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
  have h1 : codiffSelfDualOperator e (adjointConnection A) (fun _ => 0) x = 0 := by
    simp [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
  show orthogonalSumMk (P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x) (codiffSelfDualOperator e (adjointConnection A) (QuaternionicRepresentation.codiffSelfDualAdjoint e A fun _ => 0) x) = _
  rw [h0, h1]

def spinorProjection (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd (orthogonalSumFst _ _) 0
def selfDualComponentProjection (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : Fin 3) :
    DeformationDomainFiber r s V →L[ℝ] InfinitesimalGaugeAlgebra r s := piLpProj _ a ∘L orthogonalSumSnd _ _ ∘L orthogonalSumSnd _ _

theorem spinorComponentProjection_apply (u : DeformationDomainFiber r s V) : spinorProjection r s V u = orthogonalSumMk u.fst 0 := rfl
theorem selfDualComponentProjection_apply (u : DeformationDomainFiber r s V) (a : Fin 3) : selfDualComponentProjection r s V a u = u.snd.snd a := rfl

theorem spinorComponentProjection_infinitesimalActionDomain (ξ : InfinitesimalGaugeAlgebra r s) (u : DeformationDomainFiber r s V) : P.infinitesimalActionDomain ξ (spinorProjection r s V u) = spinorProjection r s V (P.infinitesimalActionDomain ξ u) := by
  have h : ∀ v : DeformationDomainFiber r s V, P.infinitesimalActionDomain ξ v = orthogonalSumMk (P.infinitesimalAction ξ v.fst)
      (orthogonalSumProd (InfinitesimalGaugeAlgebra.bracket ξ ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.bracket ξ) ∘L orthogonalSumSnd _ _) v.snd) := fun _ => rfl
  have h1 : (spinorProjection r s V u).snd = 0 := rfl
  have h2 : (spinorProjection r s V u).fst = u.fst := rfl
  have h3 : (P.infinitesimalActionDomain ξ u).fst = P.infinitesimalAction ξ u.fst := rfl
  rw [h (spinorProjection r s V u), h1, h2, map_zero, spinorComponentProjection_apply, h3]

theorem selfDualComponentProjection_infinitesimalActionDomain (ξ : InfinitesimalGaugeAlgebra r s) (u : DeformationDomainFiber r s V) (a : Fin 3) :
    InfinitesimalGaugeAlgebra.bracket ξ (selfDualComponentProjection r s V a u) = selfDualComponentProjection r s V a (P.infinitesimalActionDomain ξ u) :=
  (selfDualMap_one (InfinitesimalGaugeAlgebra.bracket ξ) u.snd.snd a).symm

theorem infinitesimalAction_orthogonalSumFst (ξ : InfinitesimalGaugeAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.infinitesimalAction ξ (orthogonalSumFst _ _ u) = orthogonalSumFst _ _ (P.infinitesimalActionDomain ξ u) := rfl

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ}
  {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W}
  {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}

theorem hasWeight_tuple_of_forall [Fact HasWeightLinearityRules] (hρ : ∀ ξ v b, ρN ξ v b = ρ ξ (v b))
    (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) {u : ι → RealFourSpace → PiLp 2 (fun _ : Fin n => W)} {w d : ℕ}
    (hu : ∀ b, F.HasWeight (fun m => associatedConnection ρ (A m)) (fun m x => u m x b) w d) :
    F.HasWeight (fun m => associatedConnection ρN (A m)) u w d := by
  have hΓ := fun m => contDiffOn_associatedConnection ρN (hA m)
  refine hasWeight_congr (hasWeight_sum hΓ fun b => hasWeight_map
    (piLpCLM fun b' => if b' = b then ContinuousLinearMap.id ℝ W else 0) hΓ (fun m x i v => ?_) (hu b))
    fun m x _ => ?_
  · ext1 b'
    simp only [associatedConnection, hρ, piLpCLM_apply]
    split_ifs <;> simp
  · ext1 b'
    have : ∀ c, (if b' = c then ContinuousLinearMap.id ℝ W else 0) (u m x c) =
        if b' = c then u m x c else 0 := fun c => by split_ifs <;> simp
    simp [this]

theorem secondOrderCovariantOperator_tuple_apply [Fact ExistsDiagonalRepresentation] [FiniteDimensional ℝ W] {act : GaugeAmbientAlgebra r s → W →L[ℝ] W}
    (ha : IsSmoothOrthogonalAction act ρ) (hr : IsSkewAdjointRepresentation ρ) (hρ : ∀ ξ v b, ρN ξ v b = ρ ξ (v b))
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {ψ : RealFourSpace → PiLp 2 (fun _ : Fin n => W)}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hψ : ContDiffOn ℝ ∞ ψ U) {x : RealFourSpace} (hx : x ∈ U)
    (b : Fin n) : sumCovariantDerivSq e (associatedConnection ρN A) ψ x b = sumCovariantDerivSq e (associatedConnection ρ A) (fun y => ψ y b) x := by
  obtain ⟨_, ρ', -, -, -, h4, h5⟩ := (Fact.out : ExistsDiagonalRepresentation) r s n W act ρ ha hr
  obtain rfl : ρ' = ρN := by
    ext1 ξ; ext1 v; ext1 b; rw [h4, hρ]
  have := fun i => (h5 e U A ψ he hA hψ x hx).1 [i, i] b
  simp only [iteratedCovariantDerivAlong] at this
  simp [sumCovariantDerivSq, this]

theorem norm_tuple_le {u : PiLp 2 (fun _ : Fin n => W)} {κ : ℝ} (h : ∀ b, ‖u b‖ ≤ κ) :
    ‖u‖ ≤ 1 + n * κ ^ 2 := by
  have h1 : ‖u‖ ^ 2 ≤ n * κ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc _ ≤ ∑ _b : Fin n, κ ^ 2 :=
          Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h b) 2
      _ = _ := by simp
  nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1)]
end

theorem estimateSystem_mono {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {S : Set RealFourSpace} {κ κ' : ℝ} {j : ℕ → RealFourSpace → ℝ}
    (h : JetDensityInequalities C N e S κ j) (hκ : κ ≤ κ') : JetDensityInequalities C N e S κ' j :=
  ⟨h.frame_isSmoothOn, h.scale_nonneg.trans hκ, h.contDiffOn, h.nonneg, h.frameGradientSq_le,
    fun k hk ε hε x hx t ht => h.le_frameSumSecondDeriv k hk ε hε x hx t (hκ.trans ht)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem norm_blockNormalization_le [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P)
    {c : Configuration 𝒜 r s V} {κ C : ℝ} (hc : 𝒜.IsNormBoundedBy c.matterField κ) (hC : M.frameGeometry.integral (fun _ _ => 1) ≤ C) :
    ‖E.blockSqNorms M c‖ ≤ κ ^ 2 * |C| := by
  have hM : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have := (hM M.frameGeometry).isFiniteMeasure_volume
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun β => ?_
  have h1 : M.frameGeometry.frameVolumeMeasure.real univ ≤ |C| := by
    refine le_trans ?_ (hC.trans (le_abs_self _))
    simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  refine (norm_integral_le_of_norm_le_const (C := κ ^ 2) (Eventually.of_forall fun q => ?_)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
  simp only [FiniteAtlas.globalize, norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_apply_le_of_isEquivariantProjection (hE.blocks.isEquivariantProjection β) _).trans
    (hc _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source q).choose_spec))) 2

theorem exists_abs_blockWeight_le {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (R : ℝ) : ∃ C, ∀ v, ‖v‖ ≤ R → ∀ β, |E.blockWeight v β| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin E.numBlocks → ℝ) R).exists_bound_of_continuousOn
    hE.contDiff_weight_constraint.1.continuous.continuousOn
  exact ⟨C, fun v hv β => (norm_le_pi_norm (E.blockWeight v) β).trans (hC v (by simpa using hv))⟩

end LocalCurvatureEstimates
end MonopoleEquations
