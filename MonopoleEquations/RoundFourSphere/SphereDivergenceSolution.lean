import MonopoleEquations.RoundFourSphere.SphereConformalDivergence
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SphereConformalDivergence
variable {r s : ℕ}

instance instSubsingletonZeroDimensionalInnerProductSpace : Subsingleton ZeroDimensionalInnerProductSpace := by
  constructor; intro a b; ext i; exact i.elim0

theorem zeroRepresentation_isQuaternionicUnitary (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := Subsingleton.elim _ _
  quaternionMul_mul := fun _ _ => Subsingleton.elim _ _
  inner_quaternionMul_left := fun _ v w => by rw [Subsingleton.elim v 0]; simp
  contDiff_groupAction := contDiff_const
  groupAction_one := Subsingleton.elim _ _
  groupAction_mul := fun _ _ => Subsingleton.elim _ _
  inner_groupAction_left := fun _ v w => by rw [Subsingleton.elim v 0]; simp
  groupAction_commute_quaternionMul := fun _ _ => Subsingleton.elim _ _

theorem divergence_neg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (w : RealFourSpace → CotangentTensor W) (x : RealFourSpace) : divergence e Γ (fun y => -w y) x = -divergence e Γ w x := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_neg, PiLp.neg_apply, Finset.sum_neg_distrib]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

def constantDeformationPath (v : TwoChartConnection r s) (T : InversionChartPair X) (S : RoundClutchedBundle v (zeroRepresentation r s) T) (hpot : S.metric.IsConnection v.roundPotentials)
    (hsm : ContDiff ℝ ∞ Frame.stereographicSphere) : DeformationPath S.bundle where
  metric := fun _ => S.metric
  coupling := fun _ => 0
  perturbation := fun _ => 0
  referencePotential := fun _ => v.roundPotentials
  isSmoothFamily_metric := fun a => by
    show ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => S.metric.frame a z.2) _
    rw [S.frame_eq_stereographicSphere a]
    exact (hsm.comp contDiff_snd).contDiffOn
  contDiff_coupling := contDiff_const
  contDiffOn_perturbation := fun _ => contDiffOn_const
  isSmoothSection_perturbation := fun _ => ⟨fun _ => contDiffOn_const, fun a b x _ => by simp⟩
  adjointAction_perturbation_eq := fun _ _ _ _ _ => by simp
  contDiffOn_referencePotential := fun a => (hpot.smooth a).comp contDiff_snd.contDiffOn fun z hz => hz.2
  isConnection_referencePotential := fun _ => hpot

theorem exists_divCovariantDeriv_sub_two_smul_eq [Fact GeometricSystemExists] [Fact SliceActionHypoelliptic] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact HypoellipticLowerOrderPerturbation]
    [Fact HypoellipticConsequences] [Fact IntegrationByPartsIdentities] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact CodiffSelfDualIdentities] (v : TwoChartConnection r s) (T : InversionChartPair X) (S : RoundClutchedBundle v (zeroRepresentation r s) T)
    (hU : ∀ a, T.toFiniteAtlas.chartTarget a = Set.univ) (hpot : S.metric.IsConnection v.roundPotentials) (hsm : ContDiff ℝ ∞ Frame.stereographicSphere) :
    ∀ F : S.bundle.adjointCocycle.smoothSections, ∃ η : S.bundle.adjointCocycle.smoothSections, ∀ a x,
      divCovariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (η.1 a) x - (2 : ℝ) • η.1 a x = F.1 a x := by
  intro F
  have hP0 := zeroRepresentation_isQuaternionicUnitary r s
  set 𝒟 := constantDeformationPath v T S hpot hsm with h𝒟
  obtain ⟨𝒮, hgeo⟩ := (Fact.out : GeometricSystemExists) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP0 S.bundle 𝒟
  have hval : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP0 S.bundle 𝒟 𝒮 hgeo
  obtain ⟨hhyp, hind, -⟩ := (Fact.out : SliceActionHypoelliptic) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP0 S.bundle 𝒟 𝒮 hgeo 0 0
  have hD := (Fact.out : GeometricSystemCorrespondence) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP0 S.bundle 𝒟 𝒮 hgeo 0
  have h0 : ∀ p q : ZeroDimensionalInnerProductSpace, (zeroRepresentation r s).infinitesimalActionDual p q = 0 := by
    intro p q; rw [Subsingleton.elim q 0]; simp [QuaternionicRepresentation.infinitesimalActionDual]; rfl
  have hform : ∀ (ξ : S.bundle.adjointCocycle.smoothSections) a x,
      (𝒮.sliceOperator 0 0 (𝒮.infinitesimalAction 0 0 ξ)).1 a x = divCovariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x := by
    intro ξ a x
    have hA : (𝒟.configuration 0 (0 : S.bundle.configCocycle.smoothSections).1).potential a = v.roundPotentials a := by
      funext y; simp [DeformationPath.configuration, h𝒟, constantDeformationPath]
    have hloc := fun y => (hD.2.2.2.2.2.2 0 a y (by rw [hU a]; trivial))
    have hd : ∀ y, ((𝒮.infinitesimalAction 0 0 ξ).1 a y).fst = -covariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) y := by
      intro y; rw [(hloc y).2.2 ξ, hA]; simp [QuaternionicRepresentation.infinitesimalGaugeAction, h𝒟, constantDeformationPath]
    have h1 := congrArg (fun z => z.fst.fst) ((hloc x).2.1 (𝒮.infinitesimalAction 0 0 ξ))
    simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation] at h1
    simp only [hd] at h1
    rw [hA] at h1
    have hdd := (Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize (S.metric.frame a) (adjointConnection (v.roundPotentials a))
      (fun y => -covariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) y) x
    simp [h𝒟, constantDeformationPath, hdd.1, divergence_neg, h0] at h1
    rw [← h1]; rfl
  have hGood := hval.infinitesimalGauge_isAdmissible
  set L := 𝒮.sliceOperator 0 0 ∘ₗ 𝒮.infinitesimalAction 0 0 with hLdef
  set K : S.bundle.adjointCocycle.smoothSections →ₗ[ℝ] S.bundle.adjointCocycle.smoothSections := (-2 : ℝ) • LinearMap.id with hK
  have hLK : ∀ (ξ : S.bundle.adjointCocycle.smoothSections) a x, ((L + K) ξ).1 a x =
      divCovariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x - (2 : ℝ) • ξ.1 a x := by
    intro ξ a x
    simp [hLdef, hK, hform, sub_eq_add_neg]
  have hKb : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.infinitesimalScale (k + 1) k K := by
    intro k; refine ⟨2, fun u => ?_⟩
    simp only [InnerProductScale.levelNorm, hK, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_eq_mul]
    rw [show (-2 : ℝ) * ((-2) * (𝒮.infinitesimalScale.innerForm k) u u) = 2 ^ 2 * (𝒮.infinitesimalScale.innerForm k) u u by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (𝒮.infinitesimalScale.inner_self_le_succ k u)) (by norm_num)
  obtain ⟨hhyp2, hind2, -⟩ := (Fact.out : HypoellipticLowerOrderPerturbation) _ 𝒮.infinitesimalScale _ 𝒮.infinitesimalScale 1 L K hGood hGood hhyp hKb
  have hinj : LinearMap.ker (L + K) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ξ hξ => ?_
    have hpt0 : ∀ a x, divCovariantDeriv (S.metric.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x = (2 : ℝ) • ξ.1 a x := by
      intro a x
      have := congrArg (fun z : S.bundle.adjointCocycle.smoothSections => z.1 a x) hξ
      simp only [hLK] at this
      exact sub_eq_zero.1 (by simpa using this)
    have hpt : ∀ a x, divCovariantDeriv (S.metric.frameGeometry.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x = (2 : ℝ) • ξ.1 a x := hpt0
    have hκ : S.bundle.adjointCocycle.IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) S.bundle.adjointCocycle hP0 : S.bundle.HasOrthogonalAssociatedCocycles S.bundle.adjointCocycle).adjointCocycle_isOrthogonalCocycle
    have hconn := ((Fact.out (p := HasSmoothOperations)) S.metric 0 hP0).adjointConnection_isMetricConnection hpot
    have hibp := ((Fact.out (p := IntegrationByPartsIdentities)) S.metric.frameGeometry S.bundle.adjointCocycle (fun a => adjointConnection (v.roundPotentials a)) hκ hconn).2.1
      ξ.1 ξ.1 ξ.2.1 ξ.2.1
    have hm := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
    have e1 : S.metric.frameGeometry.integral (fun a x => ⟪divCovariantDeriv (S.metric.frameGeometry.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x, ξ.1 a x⟫) =
        2 * S.metric.frameGeometry.integral (fun a x => ⟪ξ.1 a x, ξ.1 a x⟫) := by
      rw [← hm.integral_const_mul]; congr 1; funext a x; rw [hpt a x, real_inner_smul_left]
    have e2 : 0 ≤ S.metric.frameGeometry.integral (fun a x => ⟪covariantDeriv (S.metric.frameGeometry.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x,
        covariantDeriv (S.metric.frameGeometry.frame a) (adjointConnection (v.roundPotentials a)) (ξ.1 a) x⟫) :=
      hm.integral_nonneg fun a x _ => real_inner_self_nonneg
    have e3 : S.metric.frameGeometry.integral (fun a x => ⟪ξ.1 a x, ξ.1 a x⟫) ≤ 0 := by linarith
    have hcf := (((Fact.out (p := HasSmoothSectionCalculus)) S.metric.frameGeometry S.bundle.adjointCocycle S.bundle.adjointCocycle).isSmooth_inner hκ ξ.2.1 ξ.2.1).1
    have hz := hm.eq_zero_of_integral_nonpos hcf (fun a x _ => real_inner_self_nonneg) e3
    apply Subtype.ext
    funext a x
    have := hz a x (by rw [hU a]; trivial)
    simpa using this
  obtain ⟨-, -, hfq, -⟩ := (Fact.out : HypoellipticConsequences) _ 𝒮.infinitesimalScale _ 𝒮.infinitesimalScale 2 (L + K) hGood hGood hhyp2
  have hsurj : LinearMap.range (L + K) = ⊤ := by
    have hker0 : Module.finrank ℝ (LinearMap.ker (L + K)) = 0 := by rw [hinj]; simp
    have hq : Module.finrank ℝ (S.bundle.adjointCocycle.smoothSections ⧸ LinearMap.range (L + K)) = 0 := by
      have := hind2.trans hind
      unfold InnerProductScale.algebraicIndex at this
      rw [hker0] at this
      omega
    have := hfq
    have : Subsingleton (S.bundle.adjointCocycle.smoothSections ⧸ LinearMap.range (L + K)) := Module.finrank_zero_iff.1 hq
    exact Submodule.Quotient.subsingleton_iff.1 this
  obtain ⟨η, hη⟩ : F ∈ LinearMap.range (L + K) := hsurj ▸ Submodule.mem_top
  refine ⟨η, fun a x => ?_⟩
  rw [← hLK, hη]
end

end SphereConformalDivergence
end MonopoleEquations
