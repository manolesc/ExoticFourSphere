import MonopoleEquations.LinearizationLimits.WordValueDerivSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B)

def BoundedConfigurationAt (b κ t : ℝ) (B' : B.EquivalentOffFinite) (c : Configuration 𝒜 r s V) : Prop :=
  t ∈ Icc (-1 : ℝ) 2 ∧ (B'.metric M t).IsSmoothConfigurationSection c ∧ 𝒜.IsNormBoundedBy c.matterField b ∧ 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b ∧
    (M t).l2NormSq ((M t).localCurvature c.potential) ≤ κ

theorem exists_uniform_l2NormSq_shiftedInverse_sub_le [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections]
    [Fact WordValuesUniformlyBounded] [Fact DeformationOperatorLocalCalculus] [Fact L4CovariantDerivBound] [Fact UniformL4Bound] [Fact CovariantDerivL2Estimate] [Fact CurvatureVolumeBounded]
    (hP : P.IsQuaternionicUnitary) (hMp : CompatibleMetric.IsSmoothFamily M) {b m κ : ℝ} (hB : IsLargeShift M b m) (w : OperatorWord 𝒜 r s V)
    (hw : w.IsAdmissible B) (hne : w ≠ .field) (CS : ℝ) :
    ∃ C, ∀ t (B' : B.EquivalentOffFinite) c, BoundedConfigurationAt M b κ t B' c → ∀ u ∈ B'.1.configCocycle.smoothSections, ∀ S : 𝒜.LocalFamily (DeformationDomainFiber r s V),
      B'.1.positiveFieldCocycle.IsSmoothSection S → (M t).l2NormSq S ≤ CS * (M t).l2NormSq u →
      (M t).l2NormSq ((B'.metric M t).shiftedCompositeOperatorInverse m c.potential fun a x => S a x - P.compositeOperatorDirectionalDeriv ((B'.metric M t).frame a) (c.potential a)
        (fun y => (u a y).fst) ((B'.metric M t).wordValue m c w a) x) ≤ C * (M t).l2NormSq u := by
  have hm : 0 < m := lt_of_lt_of_le one_pos hB.1
  obtain ⟨Lp, Lm, Cp, Cm, -, hC⟩ := ((Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP).2.2.2.2.1
  have hcp : ∀ α u, ‖P.deformationOperatorPerturbation α u‖ ≤ ‖Cp‖ * ‖α‖ * ‖u‖ := fun α u => by
    rw [← (hC α).1]; exact Cp.le_opNorm₂ α u
  have hcm : ∀ α χ, ‖P.adjointOperatorPerturbation α χ‖ ≤ ‖Cm‖ * ‖α‖ * ‖χ‖ := fun α χ => by
    rw [← (hC α).2]; exact Cm.le_opNorm₂ α χ
  obtain ⟨Cv0, hCv0⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B M hP hMp b m hB w hw
  obtain ⟨Cg, -, hCg⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hMp
  have hCv : 0 ≤ max Cv0 0 := le_max_right _ _
  obtain ⟨C4', hC4'⟩ := (Fact.out : L4CovariantDerivBound) r s V X P 𝒜 B M hP hMp
    (max κ (max (max Cv0 0) ((max Cv0 0 + m * max Cv0 0) ^ 2 * Cg)))
  obtain ⟨Cce', hCce'⟩ := (Fact.out : CovariantDerivL2Estimate) r s V X P 𝒜 B M hP hMp b
  obtain ⟨Cs', hCs'⟩ := (Fact.out : UniformL4Bound) r s V X P 𝒜 B M hP hMp
  refine ⟨3 * (max CS 0 / m ^ 2 + (‖Cp‖ * max Cv0 0) ^ 2 / m + ‖Cm‖ ^ 2 *
    Real.sqrt (max C4' 0 * max Cs' 0) * ((1 + max Cce' 0) / m ^ 2 + 1 / m)), ?_⟩
  rintro t B' c ⟨ht, hc, hΦ, hF, hκ⟩ u hu S hS hSb
  have hA := hc.1.isConnection
  have O := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M t) hP
  have hw' : w.IsAdmissible B'.1 := (O.2.1 w hw).1 B'.1 B'.2.1
  have VS := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP m c hm hc).1 w hw'
  have hv : B'.1.positiveFieldCocycle.IsSmoothSection ((B'.metric M t).wordValue m c w) := VS.1.1
  have hα := (isSmoothSection_fst_and_snd_of_configCocycle (B'.metric M t) hP hu.1).1
  have hbd := hCv0 t ht B' c hc hΦ hF w (O.2.2.1 w)
  have hvb : 𝒜.IsNormBoundedBy ((B'.metric M t).wordValue m c w) (max Cv0 0) := fun a x hx =>
    (hbd.1 a x hx).trans (le_max_left _ _)
  have hsb : 𝒜.IsNormBoundedBy (w.sourceTerm P ((B'.metric M t).wordValue m c)) (max Cv0 0) := fun a x hx =>
    (hbd.2 a x hx).trans (le_max_left _ _)
  have hsob : ∀ z, B'.1.positiveFieldCocycle.IsSmoothSection z → (B'.metric M t).integralNormPowFour z ≤
      max Cs' 0 * ((B'.metric M t).l2NormSq z + (B'.metric M t).l2NormSq ((B'.metric M t).localCovariantDeriv c.potential z)) ^ 2 := by
    intro z hz
    have := hCs' t ht (DeformationDomainFiber r s V) B'.1.positiveFieldCocycle (fun a => P.domainFiberConnection ((B'.metric M t).frame a) (c.potential a))
      (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP) (isMetricConnection_of_ofSameSpinTransitions B'.2.1 (M t) (domainFiberConnection_isMetricConnection (B'.metric M t) hP hA)) z hz
    rw [integralNormPowFour_metric_eq, l2NormSq_metric_eq, l2NormSq_metric_eq]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hcov : ∀ z, B'.1.positiveFieldCocycle.IsSmoothSection z → (B'.metric M t).l2NormSq ((B'.metric M t).localCovariantDeriv c.potential z) ≤
      (B'.metric M t).l2NormSq ((B'.metric M t).localDeformationOperator c.potential z) + max Cce' 0 * (B'.metric M t).l2NormSq z := by
    intro z hz
    have := hCce' t ht B' c.potential hA hF z hz
    rw [l2NormSq_metric_eq, l2NormSq_metric_eq, l2NormSq_metric_eq]
    have e1 : (B'.metric M t).localDeformationOperator c.potential z = (M t).localDeformationOperator c.potential z := rfl
    have e2 : (B'.metric M t).localCovariantDeriv c.potential z = (M t).localCovariantDeriv c.potential z := rfl
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right (le_max_left Cce' 0) (l2NormSq_nonneg (M t) z)
    linarith
  have hDD : (B'.metric M t).l2NormSq ((B'.metric M t).localDeformationAdjoint c.potential ((B'.metric M t).localDeformationOperator c.potential ((B'.metric M t).wordValue m c w)))
      ≤ max κ (max (max Cv0 0) ((max Cv0 0 + m * max Cv0 0) ^ 2 * Cg)) := by
    have hIG := (VS.2.2.1 hne).2
    have hsm := isSmoothSection_localDeformationAdjoint (B'.metric M t) hP hA (isSmoothSection_localDeformationOperator (B'.metric M t) hP hA hv)
    have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(B'.metric M t).localDeformationAdjoint c.potential ((B'.metric M t).localDeformationOperator c.potential
        ((B'.metric M t).wordValue m c w)) a x‖ ≤ max Cv0 0 + m * max Cv0 0 := by
      intro a x hx
      have e := eq_sub_of_add_eq' (hIG.2 a x hx)
      have e' : (B'.metric M t).localDeformationAdjoint c.potential ((B'.metric M t).localDeformationOperator c.potential ((B'.metric M t).wordValue m c w)) a x =
          P.adjointChiralCodiffOperator ((B'.metric M t).frame a) (c.potential a) (P.unperturbedDeformationOperator ((B'.metric M t).frame a) (c.potential a)
            ((B'.metric M t).wordValue m c w a)) x := rfl
      rw [e', e]
      calc _ ≤ ‖w.sourceTerm P ((B'.metric M t).wordValue m c) a x‖ + ‖m • (B'.metric M t).wordValue m c w a x‖ :=
              norm_sub_le _ _
          _ = ‖w.sourceTerm P ((B'.metric M t).wordValue m c) a x‖ + m * ‖(B'.metric M t).wordValue m c w a x‖ := by
              rw [norm_smul, Real.norm_of_nonneg hm.le]
          _ ≤ max Cv0 0 + m * max Cv0 0 :=
              add_le_add (hsb a x hx) (mul_le_mul_of_nonneg_left (hvb a x hx) hm.le)
    have := l2NormSq_le_of_norm_le_const (B'.metric M t) (isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq hsm)
      (add_nonneg hCv (mul_nonneg hm.le hCv)) hpt
    refine this.trans ?_
    rw [integral_frameGeometry_metric_eq]
    calc _ ≤ (max Cv0 0 + m * max Cv0 0) ^ 2 * Cg :=
          mul_le_mul_of_nonneg_left (hCg t ht).2.1 (sq_nonneg _)
      _ ≤ _ := le_max_of_le_right (le_max_right _ _)
  have h4 : (B'.metric M t).integralNormPowFour ((B'.metric M t).localDeformationOperator c.potential ((B'.metric M t).wordValue m c w)) ≤ max C4' 0 := by
    have := (hC4' t ht B' c.potential hA (hκ.trans (le_max_left _ _)) _ hv
      (fun a x hx => (hvb a x hx).trans (le_max_of_le_right (le_max_left _ _)))
      (by rw [← l2NormSq_metric_eq M B' t]; exact hDD)).2
    rw [integralNormPowFour_metric_eq]
    exact this.trans (le_max_left _ _)
  have key := l2NormSq_shiftedInverse_sub_directionalDeriv_le (B'.metric M t) hP hm hA hS hα hv (norm_nonneg Cp) hCv (norm_nonneg Cm)
    (le_max_right Cs' 0) (le_max_right Cce' 0) (le_max_right C4' 0) hvb hcp hcm hsob hcov h4
  simp only [l2NormSq_metric_eq] at key
  have hαu : (M t).l2NormSq (fun a x => (u a x).fst) ≤ (M t).l2NormSq u := by
    have := l2NormSq_le_of_norm_le_mul (M t) (isContinuous_norm_of_isSmoothSection (cotangentAdjointCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq hα)
      (isContinuous_norm_of_configCocycle (B'.metric M t) hP hu.1) zero_le_one fun a x _ => by
        rw [one_mul]; exact WithLp.norm_fst_le (x := u a x)
    simpa using this
  have hu0 := l2NormSq_nonneg (M t) u
  have hS' : (M t).l2NormSq S ≤ max CS 0 * (M t).l2NormSq u :=
    hSb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0)
  have t1 : (M t).l2NormSq S / m ^ 2 ≤ max CS 0 * (M t).l2NormSq u / m ^ 2 := by gcongr
  have t2 : (‖Cp‖ * max Cv0 0) ^ 2 * (M t).l2NormSq (fun a x => (u a x).fst) / m ≤
      (‖Cp‖ * max Cv0 0) ^ 2 * (M t).l2NormSq u / m := by gcongr
  have hK3 : 0 ≤ ‖Cm‖ ^ 2 * Real.sqrt (max C4' 0 * max Cs' 0) * ((1 + max Cce' 0) / m ^ 2 + 1 / m) := by
    have : 0 ≤ max Cce' 0 := le_max_right _ _
    positivity
  have t3 := mul_le_mul_of_nonneg_left hαu hK3
  refine key.trans ?_
  have e : 3 * (max CS 0 * (M t).l2NormSq u / m ^ 2 + (‖Cp‖ * max Cv0 0) ^ 2 * (M t).l2NormSq u / m +
      ‖Cm‖ ^ 2 * Real.sqrt (max C4' 0 * max Cs' 0) * ((1 + max Cce' 0) / m ^ 2 + 1 / m) *
        (M t).l2NormSq u) = 3 * (max CS 0 / m ^ 2 + (‖Cp‖ * max Cv0 0) ^ 2 / m + ‖Cm‖ ^ 2 *
    Real.sqrt (max C4' 0 * max Cs' 0) * ((1 + max Cce' 0) / m ^ 2 + 1 / m)) * (M t).l2NormSq u := by ring
  rw [← e]
  linarith

end WordValueDerivBound
