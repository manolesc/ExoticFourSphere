import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseSupBound

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem norm_le_of_shifted_eq_of_inner_nonpos {m K C Cw q : ℝ} {f v L D : DeformationDomainFiber r s V} (hf : m • v + D = f) (hfC : ‖f‖ ≤ C)
    (hL : ⟪L, v⟫ ≤ 0) (hZ : ‖D + L‖ ≤ Cw * q * ‖v‖) (hq : Cw * q ≤ K) (hm : K + 1 ≤ m) :
    ‖v‖ ≤ C := by
  have h1 : ⟪f, v⟫ = m * ‖v‖ ^ 2 + ⟪D + L, v⟫ - ⟪L, v⟫ := by
    rw [← hf, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have h2 : ⟪f, v⟫ ≤ C * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hfC (norm_nonneg _))
  have h3 : -(‖D + L‖ * ‖v‖) ≤ ⟪D + L, v⟫ := by
    have := abs_real_inner_le_norm (D + L) v; linarith [neg_abs_le ⟪D + L, v⟫]
  have h4 : ‖D + L‖ * ‖v‖ ≤ K * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hZ (norm_nonneg v)
    have h5 : Cw * q * ‖v‖ * ‖v‖ ≤ K * ‖v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖v‖); nlinarith
    linarith
  have hv := norm_nonneg v
  have hC : 0 ≤ C := (norm_nonneg f).trans hfC
  have h6 : ‖v‖ ^ 2 ≤ C * ‖v‖ := by nlinarith
  rcases hv.eq_or_lt with h | h
  · rw [← h]; exact hC
  · nlinarith

theorem isNormBoundedBy_shiftedCompositeOperatorInverse [Fact CompositeOperatorCurvatureBound] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (M' : CompatibleMetric B) {Cw K m : ℝ}
    (hW : ∀ e U A, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ∀ x ∈ U, ∀ u : RealFourSpace → DeformationDomainFiber r s V,
      ContDiffOn ℝ ∞ u U →
      ‖P.adjointChiralCodiffOperator e A (P.unperturbedDeformationOperator e A u) x + divCovariantDeriv e (P.domainFiberConnection e A) u x‖ ≤ Cw * (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖)
    (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M'.IsConnection A)
    (hK : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Cw * (‖selfDualFieldStrength (M'.frame a) (A a) x‖ + ‖(M'.frame a).curvatureAsTensor x‖) ≤ K)
    (hm0 : 0 < m) (hm : K + 1 ≤ m) (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ) (hf : B.positiveFieldCocycle.IsSmoothSection f)
    (hfC : 𝒜.IsNormBoundedBy f C) : 𝒜.IsNormBoundedBy (M'.shiftedCompositeOperatorInverse m A f) C := by
  have hGr := ((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B M' hP m A hm0 hA).2 f hf
  have hIs := hGr.1
  set u := M'.shiftedCompositeOperatorInverse m A f with hu_def
  have hu : B.positiveFieldCocycle.IsSmoothSection u := hIs.1.1
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M' hP
  have hval : B.positiveFieldCocycle.IsOrthogonalCocycle := hD.1
  have hconn := (hD.2.2.2.2.2.2.2.2 A hA).1
  have hatlas : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hnorm := ((‹Fact HasSmoothSectionCalculus›).out M'.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmooth_norm_sq hval hu
  intro a x hx
  obtain ⟨b, y, hy, hmax⟩ := hatlas.exists_forall_le hnorm.2.1 a x hx
  have hU : IsOpen (𝒜.chartTarget b) := hatlas.isOpen_chartTarget b
  have hloc : IsLocalMax (fun z => ‖u b z‖ ^ 2) y :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hmax b z hz
  have hC2 : ContDiffAt ℝ 2 (fun z => ‖u b z‖ ^ 2) y :=
    ((hnorm.2.2 b).contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hmx := ((Fact.out : LocalMaxAndSecondDerivInCoordinates).covariantDeriv_eq_zero_and_nonpos_of_isLocalMax ((M'.frame_isSmoothOn b)) y hy hC2 hloc).2
  have hlap := (Fact.out : ScalarIdentities).traceSecondCovariantDeriv_normSq (M'.frame_isSmoothOn b) (hconn.isMetricOn b) (hu.1 b) y hy
  have hLneg : ⟪divCovariantDeriv (M'.frame b) (P.domainFiberConnection (M'.frame b) (A b)) (u b) y, u b y⟫ ≤ 0 := by
    rw [hlap] at hmx; nlinarith [sq_nonneg ‖covariantDeriv (M'.frame b) (P.domainFiberConnection (M'.frame b) (A b)) (u b) y‖]
  have hgr := hIs.2 b y hy
  have hZ := hW (M'.frame b) (𝒜.chartTarget b) (A b) (M'.frame_isSmoothOn b) (hA.smooth b) y hy (u b) (hu.1 b)
  have hby : ‖u b y‖ ≤ C := norm_le_of_shifted_eq_of_inner_nonpos hgr (hfC b y hy) hLneg hZ (hK b y hy) hm
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfC b y hy)
  have h1 : ‖u a x‖ ^ 2 ≤ ‖u b y‖ ^ 2 := hmax a x hx
  have h2 : ‖u b y‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hby 2
  nlinarith [norm_nonneg (u a x)]

end ShiftedInverseSupBound

open ShiftedInverseSupBound in
theorem shiftedCompositeOperatorInverse_sup_bound [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] : ExistsLargeShift := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM b
  obtain ⟨Cw, hCw0, hW⟩ := (Fact.out : CompositeOperatorCurvatureBound) r s V P (fun _ => 0) hP
  obtain ⟨Cg, hCg0, hG⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B M hP hM
  refine ⟨Cw * (|b| + Cg) + 1, by nlinarith [abs_nonneg b], ?_⟩
  intro t ht B' A hA hF f C hf hfC
  refine isNormBoundedBy_shiftedCompositeOperatorInverse hP (B'.metric M t) (fun e U A he hA x hx u hu => (hW e U A he hA x hx).1 u hu) A hA
    (K := Cw * (|b| + Cg)) ?_ (by nlinarith [abs_nonneg b]) le_rfl f C hf hfC
  intro a x hx
  have h1 : ‖selfDualFieldStrength ((M t).frame a) (A a) x‖ ≤ b := hF a x hx
  have h2 : ‖((M t).frame a).curvatureAsTensor x‖ ≤ Cg := (hG t ht).1 a x hx
  have h3 : ‖selfDualFieldStrength ((M t).frame a) (A a) x‖ + ‖((M t).frame a).curvatureAsTensor x‖ ≤ |b| + Cg := by
    linarith [le_abs_self b]
  exact mul_le_mul_of_nonneg_left h3 hCw0.le

instance instFactExistsLargeShift
    [Fact CompositeOperatorCurvatureBound] [Fact CurvatureVolumeBounded] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact ScalarIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] : Fact ExistsLargeShift := ⟨shiftedCompositeOperatorInverse_sup_bound⟩

end MonopoleEquations
