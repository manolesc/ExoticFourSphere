import MonopoleEquations.NeckSplicingLimits.ThickenedAdjointKernelMembership
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedCokernelSpace
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (h : 𝒜.IsContinuous f) (c : ℝ) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [h.1 a b x hx], fun a => continuousOn_const.mul (h.2 a)⟩

theorem isContinuous_inner_of_mem_smoothSections [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (G : OrthonormalFrameMetric 𝒜)
    {u w : 𝒜.LocalFamily V} (hu : u ∈ B.negativeActionCocycle.smoothSections) (hw : w ∈ B.negativeActionCocycle.smoothSections) : 𝒜.IsContinuous fun a x => ⟪u a x, w a x⟫ := by
  have hb : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  exact ((hc G B.negativeActionCocycle B.negativeActionCocycle).isSmooth_inner (hb (B := B) B.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle hu.1 hw.1).1

abbrev ThickenedBubbleSpace (𝒜 : FiniteAtlas X) (V : Type) (N n : ℕ) : Type := ThickenedTargetSpace 𝒜 V N × (Fin n → RealFourSpace → V)
def totalInner {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N n : ℕ} (x y : ThickenedBubbleSpace 𝒜 V N n) : ℝ :=
  ThickeningChoice.spinorParameterInner M x.1 y.1 + ∑ v, ∫ z, ⟪x.2 v z, y.2 v z⟫
def IsAdmissible (B : LiftedPrincipalBundle P 𝒜) {N n : ℕ} (x : ThickenedBubbleSpace 𝒜 V N n) : Prop :=
  x.1.1 ∈ B.negativeActionCocycle.smoothSections ∧ ∀ v, Continuous (x.2 v) ∧ MemLp (x.2 v) 2

theorem spinorParameterInner_comm {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ} (ξ ξ' : ThickenedTargetSpace 𝒜 V N) :
    ThickeningChoice.spinorParameterInner M ξ ξ' = ThickeningChoice.spinorParameterInner M ξ' ξ := by
  unfold ThickeningChoice.spinorParameterInner
  have e : (fun a x => ⟪ξ.1 a x, ξ'.1 a x⟫) = fun a x => ⟪ξ'.1 a x, ξ.1 a x⟫ := by
    funext a x; exact real_inner_comm _ _
  rw [e, real_inner_comm ξ.2.1, real_inner_comm ξ.2.2]

theorem spinorParameterInner_add_smul_left [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N : ℕ} {ξ ξ' ζ : ThickenedTargetSpace 𝒜 V N} (h1 : ξ.1 ∈ B.negativeActionCocycle.smoothSections) (h2 : ξ'.1 ∈ B.negativeActionCocycle.smoothSections) (h3 : ζ.1 ∈ B.negativeActionCocycle.smoothSections)
    (c : ℝ) : ThickeningChoice.spinorParameterInner M (ξ + c • ξ') ζ = ThickeningChoice.spinorParameterInner M ξ ζ + c * ThickeningChoice.spinorParameterInner M ξ' ζ := by
  have hm : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  unfold ThickeningChoice.spinorParameterInner
  have e : (fun a x => ⟪(ξ + c • ξ').1 a x, ζ.1 a x⟫) =
      fun a x => ⟪ξ.1 a x, ζ.1 a x⟫ + c * ⟪ξ'.1 a x, ζ.1 a x⟫ := by
    funext a x; simp [inner_add_left, real_inner_smul_left]
  rw [e, (hm M.frameGeometry).integral_add (isContinuous_inner_of_mem_smoothSections hP M.frameGeometry h1 h3) (isContinuous_const_mul (isContinuous_inner_of_mem_smoothSections hP M.frameGeometry h2 h3) c),
    (hm M.frameGeometry).integral_const_mul]
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, inner_add_left,
    real_inner_smul_left]
  ring

theorem totalInner_comm {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N n : ℕ} (x y : ThickenedBubbleSpace 𝒜 V N n) : totalInner M x y = totalInner M y x := by
  unfold totalInner
  rw [spinorParameterInner_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1; funext z; exact real_inner_comm _ _

theorem totalInner_add_smul_left [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N n : ℕ} {x y w : ThickenedBubbleSpace 𝒜 V N n} (hx : IsAdmissible B x) (hy : IsAdmissible B y) (hw : IsAdmissible B w) (c : ℝ) :
    totalInner M (x + c • y) w = totalInner M x w + c * totalInner M y w := by
  unfold totalInner
  rw [show (x + c • y).1 = x.1 + c • y.1 from rfl, spinorParameterInner_add_smul_left hP M hx.1 hy.1 hw.1 c]
  have e : ∀ v, ∫ z, ⟪(x + c • y).2 v z, w.2 v z⟫ =
      (∫ z, ⟪x.2 v z, w.2 v z⟫) + c * ∫ z, ⟪y.2 v z, w.2 v z⟫ := by
    intro v
    have : (fun z => ⟪(x + c • y).2 v z, w.2 v z⟫) =
        fun z => ⟪x.2 v z, w.2 v z⟫ + c * ⟪y.2 v z, w.2 v z⟫ := by
      funext z; simp [inner_add_left, real_inner_smul_left]
    rw [this, integral_add (integrable_inner_of_continuous_memLp (hx.2 v) (hw.2 v)) ((integrable_inner_of_continuous_memLp (hy.2 v) (hw.2 v)).const_mul c),
      integral_const_mul]
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem totalInner_self_nonneg_and_eq_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N n : ℕ} {x : ThickenedBubbleSpace 𝒜 V N n} (hx : IsAdmissible B x) : 0 ≤ totalInner M x x ∧ (totalInner M x x = 0 → x = 0) := by
  have hm : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hA : 0 ≤ M.frameGeometry.integral (fun a z => ⟪x.1.1 a z, x.1.1 a z⟫) :=
    (hm M.frameGeometry).integral_nonneg fun a z _ => real_inner_self_nonneg
  have hB1 : 0 ≤ ⟪x.1.2.1, x.1.2.1⟫ := real_inner_self_nonneg
  have hB2 : 0 ≤ ⟪x.1.2.2, x.1.2.2⟫ := real_inner_self_nonneg
  have hC : ∀ v, 0 ≤ ∫ z, ⟪x.2 v z, x.2 v z⟫ := fun v => integral_nonneg fun z => real_inner_self_nonneg
  have hS : 0 ≤ ∑ v, ∫ z, ⟪x.2 v z, x.2 v z⟫ := Finset.sum_nonneg fun v _ => hC v
  have hI : totalInner M x x = M.frameGeometry.integral (fun a z => ⟪x.1.1 a z, x.1.1 a z⟫) + ⟪x.1.2.1, x.1.2.1⟫ +
      ⟪x.1.2.2, x.1.2.2⟫ + ∑ v, ∫ z, ⟪x.2 v z, x.2 v z⟫ := rfl
  refine ⟨by rw [hI]; linarith, fun h0 => ?_⟩
  rw [hI] at h0
  have eA : M.frameGeometry.integral (fun a z => ⟪x.1.1 a z, x.1.1 a z⟫) = 0 := by linarith
  have eB1 : ⟪x.1.2.1, x.1.2.1⟫ = 0 := by linarith
  have eB2 : ⟪x.1.2.2, x.1.2.2⟫ = 0 := by linarith
  have eS : ∑ v, ∫ z, ⟪x.2 v z, x.2 v z⟫ = 0 := by linarith
  have eC := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hC v).1 eS
  have h1 : x.1.1 = 0 := by
    funext a z
    by_cases hz : z ∈ 𝒜.chartTarget a
    · have := (hm M.frameGeometry).eq_zero_of_integral_nonpos (isContinuous_inner_of_mem_smoothSections hP M.frameGeometry hx.1 hx.1) (fun a z _ => real_inner_self_nonneg)
        eA.le a z hz
      simpa using inner_self_eq_zero.1 this
    · simpa using hx.1.2 a z hz
  have h2 : ∀ v, x.2 v = 0 := by
    intro v
    have hint := integrable_inner_of_continuous_memLp (hx.2 v) (hx.2 v)
    have hae := (integral_eq_zero_iff_of_nonneg (fun z => real_inner_self_nonneg) hint).1
      (eC v (Finset.mem_univ v))
    have hcont : Continuous fun z => ⟪x.2 v z, x.2 v z⟫ := (hx.2 v).1.inner (hx.2 v).1
    have heq := (hcont.ae_eq_iff_eq volume continuous_zero).1 hae
    funext z
    simpa using inner_self_eq_zero.1 (congrFun heq z)
  exact Prod.ext (Prod.ext h1 (Prod.ext (inner_self_eq_zero.1 eB1) (inner_self_eq_zero.1 eB2)))
    (funext h2)

end ThickenedCokernelSpace
end MonopoleEquations
