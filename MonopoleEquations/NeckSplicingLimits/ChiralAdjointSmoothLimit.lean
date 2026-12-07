import MonopoleEquations.NeckSplicingLimits.ChartLimitSmoothConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace BoundedSolutionChartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def adjointZerothOrderTerm (P : QuaternionicRepresentation r s V) : (Fin 4 → V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  ∑ i, (ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i)) ∘L ContinuousLinearMap.proj i

theorem adjointZerothOrderTerm_apply (P : QuaternionicRepresentation r s V) (Γ : Fin 4 → V →L[ℝ] V) (v : V) :
    adjointZerothOrderTerm P Γ v = ∑ i, P.adjointSymbol i (Γ i v) := by
  simp [adjointZerothOrderTerm]

theorem firstOrderOperator_eq_neg_chiralOperatorAdjoint (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → V) (x : RealFourSpace) :
    firstOrderOperatorWithPotential e P.adjointSymbol (fun y => adjointZerothOrderTerm P (P.negativeSpinorConnection e A y)) u x = -P.chiralOperatorAdjoint e A u x := by
  simp only [firstOrderOperatorWithPotential, QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, neg_neg, covariantFirstOrderOperator, covariantDerivAlong, adjointZerothOrderTerm_apply, map_add, Finset.sum_add_distrib]

theorem eventually_mem_unitary_of_isCompact {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {O Q : Set RealFourSpace}
    (hg : EventuallyUnitaryLocally l g O) (hQO : Q ⊆ O) (hQ : IsCompact Q) :
    ∀ᶠ n in l, ∀ y ∈ Q, g n y ∈ unitary (GaugeAmbientAlgebra r s) := by
  choose! ρ hρ hev using hg
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' (fun x _ => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x (hQO hx)))
  have h2 : ∀ᶠ n in l, ∀ x ∈ t, IsSmoothUnitaryOn (g n) (ball x.1 (ρ x.1)) :=
    (Filter.eventually_all_finset t).2 fun x _ => hev x.1 (hQO x.2)
  filter_upwards [h2] with n hn y hy
  have hy' := ht hy
  simp only [mem_iUnion] at hy'
  obtain ⟨x, hxt, hyx⟩ := hy'
  exact (hn x hxt).mem_unitary y hyx

theorem exists_smooth_limit_of_chiralOperatorAdjoint_eq [Fact LocalLimitOffFinite] [Fact ConnectionContinuousDependence] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact TendstoSmoothLocallyClosureProperties] [Fact FieldEquationTransitionCovariance]
    [Fact ConnectionTransitionCovariance] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    (hactM : ∀ g v, P.groupAction g v = P.negativeAction (1, 1, g) v) (hactP : ∀ g v, P.groupAction g v = P.positiveAction (1, 1, g) v)
    (hsm : ContDiff ℝ ∞ P.negativeAction) (hiso : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, ‖P.groupAction g v‖ = ‖v‖)
    {ι : Type} (l : Ultrafilter ι) {U Sa : Set RealFourSpace} (hU : IsOpen U) (hSa : Sa.Finite)
    (e : ι → Frame) (e' : Frame) (he : ∀ n, (e n).IsSmoothOn U) (he' : e'.IsSmoothOn U)
    (hee : TendstoSmoothLocally (l : Filter ι) U e e') (A : ι → GaugePotential r s) (A' : GaugePotential r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U) (hA' : ContDiffOn ℝ ∞ A' U)
    (hAA : TendstoSmoothLocally (l : Filter ι) (U \ Sa) (fun n => gaugeTransform (e n) (g n) (A n)) A')
    (hg : EventuallyUnitaryLocally (l : Filter ι) g (U \ Sa))
    (ξ : ι → RealFourSpace → V) (hξ : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ξ n) U)
    (w : ι → RealFourSpace → V) (w' : RealFourSpace → V) (hw' : ContDiffOn ℝ ∞ w' U)
    (heq : ∀ᶠ n in (l : Filter ι), ∀ x ∈ U, P.chiralOperatorAdjoint (e n) (A n) (ξ n) x = w n x)
    (hww : TendstoSmoothLocally (l : Filter ι) (U \ Sa) (fun n x => P.groupAction (g n x) (w n x)) w')
    (μ : RealFourSpace → ℝ) (hμ : ContinuousOn μ U) (hμ0 : ∀ x ∈ U, 0 < μ x) (E : ℝ)
    (hL2 : ∀ Q ⊆ U \ Sa, IsCompact Q → ∀ᶠ n in (l : Filter ι), ∫ y in Q, ‖ξ n y‖ ^ 2 * μ y ≤ E) :
    ∃ u', ContDiffOn ℝ ∞ u' U ∧ TendstoSmoothLocally (l : Filter ι) (U \ Sa) (fun n x => P.groupAction (g n x) (ξ n x)) u' ∧
      ∀ x ∈ U, P.chiralOperatorAdjoint e' A' u' x = w' x := by
  have hO : IsOpen (U \ Sa) := hU.sdiff hSa.isClosed
  have hOU : U \ Sa ⊆ U := diff_subset
  have he'O : e'.IsSmoothOn (U \ Sa) := ⟨hO, he'.contDiffOn.mono hOU, fun x hx => he'.isInvertible x (hOU hx)⟩
  have hcl : IsAnticommutingSymbol P.adjointSymbol := ((Fact.out : DeformationOperatorIsCovariantFirstOrder) r s V P 0 hP).2.2.1
  have hcc := (Fact.out : ConnectionContinuousDependence) r s V P 0 hP ι l (U \ Sa) e e'
    (fun n => gaugeTransform (e n) (g n) (A n)) A' he'O (tendstoSmoothLocally_mono hee hO hOU) hAA
  have hbb : TendstoSmoothLocally (l : Filter ι) (U \ Sa)
      (fun n x => adjointZerothOrderTerm P (P.negativeSpinorConnection (e n) (gaugeTransform (e n) (g n) (A n)) x)) (fun x => adjointZerothOrderTerm P (P.negativeSpinorConnection e' A' x)) :=
    tendstoSmoothLocally_clm_comp l (adjointZerothOrderTerm P) hcc.1
  have hb' : ContDiffOn ℝ ∞ (fun x => adjointZerothOrderTerm P (P.negativeSpinorConnection e' A' x)) U := by
    have h0 := (Fact.out : ConnectionContinuousDependence) r s V P 0 hP ι l U (fun _ => e') e' (fun _ => A') A' he'
      (tendstoSmoothLocally_const l hU he'.contDiffOn) (tendstoSmoothLocally_const l hU hA')
    exact (adjointZerothOrderTerm P).contDiff.comp_contDiffOn h0.1.contDiffOn
  have hloc : ∀ x ∈ U \ Sa, ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n) (ball x ρ) ∧
      ContDiffOn ℝ ∞ (A n) (ball x ρ) ∧ ContDiffOn ℝ ∞ (ξ n) (ball x ρ) ∧
      ∀ y ∈ ball x ρ, P.chiralOperatorAdjoint (e n) (A n) (ξ n) y = w n y := by
    intro x hx
    obtain ⟨ρ, hρ, hev⟩ := hg x hx
    obtain ⟨ρ0, hρ0, hb0⟩ := Metric.isOpen_iff.1 hU x hx.1
    have hsub : ball x (min ρ ρ0) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hb0
    refine ⟨min ρ ρ0, lt_min hρ hρ0, hsub, ?_⟩
    filter_upwards [hev, hA, hξ, heq] with n h1 h2 h3 h4
    exact ⟨⟨h1.contDiffOn.mono (ball_subset_ball (min_le_left _ _)),
      fun y hy => h1.mem_unitary y (ball_subset_ball (min_le_left _ _) hy)⟩, h2.mono hsub, h3.mono hsub,
      fun y hy => h4 y (hsub hy)⟩
  have hcop : TendstoSmoothLocally (l : Filter ι) (U \ Sa) (fun n => firstOrderOperatorWithPotential (e n) P.adjointSymbol
      (fun x => adjointZerothOrderTerm P (P.negativeSpinorConnection (e n) (gaugeTransform (e n) (g n) (A n)) x)) (fun x => P.groupAction (g n x) (ξ n x)))
      (fun x => -w' x) := by
    have hneg := tendstoSmoothLocally_clm_comp l (-ContinuousLinearMap.id ℝ V) hww
    refine tendstoSmoothLocally_congr l hneg (fun x _ => by simp) ?_
    intro x hx
    obtain ⟨ρ, hρ, hsub, hev⟩ := hloc x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [hev] with n ⟨hu, hAn, hξn, hadj⟩
    intro y hy
    have heB : (e n).IsSmoothOn (ball x ρ) :=
      ⟨isOpen_ball, (he n).contDiffOn.mono hsub, fun z hz => (he n).isInvertible z (hsub hz)⟩
    have hTC := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition heB hu.contDiffOn hu.mem_unitary
    have hTE := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := gaugeTransform (e n) (g n) (A n))
      (Φ := fun z => P.groupAction (g n z) (ξ n z)) hP hTC.1 hAn hξn
      (fun z _ => by rw [hTC.2])).2 (fun z _ => hactM _ _) y hy
    dsimp only
    rw [firstOrderOperator_eq_neg_chiralOperatorAdjoint, hTE]
    simp only [id]
    rw [hadj y hy, ← hactP]
    simp
  have hsmu : ∀ x ∈ U \ Sa, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι),
      ContDiffOn ℝ ∞ (fun y => P.groupAction (g n y) (ξ n y)) (ball x ρ) := by
    intro x hx
    obtain ⟨ρ, hρ, -, hev⟩ := hloc x hx
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [hev] with n hn
    obtain ⟨hu, -, hξn, -⟩ := hn
    have : (fun y => P.groupAction (g n y) (ξ n y)) = fun y => P.negativeAction (1, 1, g n y) (ξ n y) :=
      funext fun y => hactM _ _
    rw [this]
    exact (hsm.comp_contDiffOn (contDiffOn_const.prodMk (contDiffOn_const.prodMk hu.contDiffOn))).clm_apply hξn
  have hL2' : ∀ Q ⊆ U \ Sa, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι),
      (∫ y in Q, ‖P.groupAction (g n y) (ξ n y)‖ ^ 2 * μ y) ≤ E + η := by
    intro Q hQ hQc η hη
    filter_upwards [hL2 Q hQ hQc, eventually_mem_unitary_of_isCompact hg hQ hQc] with n h1 h2
    rw [setIntegral_congr_fun (g := fun y => ‖ξ n y‖ ^ 2 * μ y) hQc.measurableSet
      (fun y hy => by simp only [hiso _ (h2 y hy)])]
    linarith
  obtain ⟨u', hu', hconv, hceq, -, -⟩ := (Fact.out : LocalLimitOffFinite) V V P.adjointSymbol ι l U Sa e e'
    (fun n x => adjointZerothOrderTerm P (P.negativeSpinorConnection (e n) (gaugeTransform (e n) (g n) (A n)) x)) (fun x => adjointZerothOrderTerm P (P.negativeSpinorConnection e' A' x))
    (fun x => -w' x) (fun n x => P.groupAction (g n x) (ξ n x)) μ E hcl hSa he' (tendstoSmoothLocally_mono hee hO hOU) hbb hb'
    hcop hw'.neg hsmu hμ hμ0 hL2'
  refine ⟨u', hu', hconv, fun x hx => ?_⟩
  have := hceq x hx
  rw [firstOrderOperator_eq_neg_chiralOperatorAdjoint] at this
  exact neg_inj.1 this
end BoundedSolutionChartLimit
end MonopoleEquations
