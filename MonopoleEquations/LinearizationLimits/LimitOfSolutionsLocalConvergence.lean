import MonopoleEquations.LinearizationLimits.LimitSolutionCorrespondence
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isNormBoundedBy_mono {W : Type} [NormedAddCommGroup W] {u : 𝒜.LocalFamily W} {C C' : ℝ} (h : 𝒜.IsNormBoundedBy u C)
    (hC : C ≤ C') : 𝒜.IsNormBoundedBy u C' := fun a x hx => (h a x hx).trans hC

theorem isAdmissible_of_mem_subwords {B : LiftedPrincipalBundle P 𝒜} : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → ∀ w' ∈ w.subwords, w'.IsAdmissible B
  | .field, _, w', hw => by simp only [OperatorWord.subwords, List.mem_singleton] at hw; subst hw; trivial
  | .constant _, _, w', hw => by simp only [OperatorWord.subwords, List.mem_singleton] at hw; subst hw; trivial
  | .applyMap _ w, h, w', hw => by
      simp only [OperatorWord.subwords, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact h
      · exact isAdmissible_of_mem_subwords h.2 w' hw
  | .momentMap w w'', h, v, hv => by
      simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hv | hv
      · exact h
      · exact isAdmissible_of_mem_subwords h.1 v hv
      · exact isAdmissible_of_mem_subwords h.2 v hv
  | .action w w'', h, v, hv => by
      simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hv | hv
      · exact h
      · exact isAdmissible_of_mem_subwords h.1 v hv
      · exact isAdmissible_of_mem_subwords h.2 v hv

theorem mem_subwords_self (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

theorem isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) {u : 𝒜.LocalFamily (SelfDualTensor W)} (hu : (B.selfDualCocycle κ).IsSmoothSection u) :
    (B'.selfDualCocycle κ).IsSmoothSection u :=
  ⟨hu.1, fun a b x hx => by rw [hu.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩

theorem linearBundleMap_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {o : LinearBundleMap 𝒜 r s V}, o.IsAdmissible B → o.IsAdmissible B'
  | .smulByFunction _, ho => ho
  | .imaginaryQuaternionMul _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .selfDualToScalar _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .scalarToSelfDual _, ho => isSmoothSection_selfDualCocycle_of_hasSameSpinTransitions h _ ho
  | .couplingScale _, ho => ho
  | .blockProjection _, ho => ho

theorem operatorWord_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → w.IsAdmissible B'
  | .field, _ => trivial
  | .constant _, _ => trivial
  | .applyMap _ _, hw => ⟨linearBundleMap_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩
  | .momentMap _ _, hw => ⟨operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩
  | .action _ _, hw => ⟨operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.1, operatorWord_isAdmissible_of_hasSameSpinTransitions h hw.2⟩

theorem thickening_isAdmissible_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) : p.IsAdmissible B' :=
  ⟨hp.1, fun i => operatorWord_isAdmissible_of_hasSameSpinTransitions h (hp.2.1 i), hp.2.2⟩

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem tendstoSmoothLocally_const_of_tendsto {l : Filter ι} {U : Set RealFourSpace} {c : ι → W} {c' : W} (hU : IsOpen U)
    (h : Tendsto c l (𝓝 c')) : TendstoSmoothLocally l U (fun n (_ : RealFourSpace) => c n) (fun _ => c') := by
  refine ⟨hU, contDiffOn_const, fun x _ k => ⟨1, one_pos, fun ε hε => ?_⟩⟩
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with n hn
  refine ⟨contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq, ← dist_eq_norm]; exact hn.le
  · rw [iteratedFDeriv_const_of_ne hj.ne', iteratedFDeriv_const_of_ne hj.ne']
    simpa using hε.le

theorem tendstoSmoothLocally_of_eqOn_limit [Fact TendstoSmoothLocallyProperties] {l : Ultrafilter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W}
    {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g) (hg : ∀ x ∈ U, g' x = g x) :
    TendstoSmoothLocally (l : Filter ι) U f g' :=
  SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto h.isOpen (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h) fun x hx => by
    rw [hg x hx]; exact SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h x hx

theorem norm_le_of_norm_le_off_finite {U F : Set RealFourSpace} (hU : IsOpen U) (hF : F.Finite) {f : RealFourSpace → W}
    (hf : ContinuousOn f U) {C : ℝ} (h : ∀ x ∈ U, x ∉ F → ‖f x‖ ≤ C) : ∀ x ∈ U, ‖f x‖ ≤ C := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ∀ᶠ y in 𝓝 x, C < ‖f y‖ :=
    (hf.continuousAt (hU.mem_nhds hx)).norm.eventually (lt_mem_nhds hlt)
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have h3 : ∀ᶠ y in 𝓝 x, y ∉ F \ {x} :=
    ((hF.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
  have h4 : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    ((h2.filter_mono nhdsWithin_le_nhds).and ((h3.filter_mono nhdsWithin_le_nhds).and h4))).exists
  have hyF : y ∉ F := fun h => hy3 ⟨h, hy4⟩
  exact absurd (h y hy2 hyF) (not_le.2 hy1)

theorem eqOn_of_eqOn_off_finite {U F : Set RealFourSpace} (hU : IsOpen U) (hF : F.Finite) {f g : RealFourSpace → W}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ x ∈ U, x ∉ F → f x = g x) :
    ∀ x ∈ U, f x = g x := by
  intro x hx
  have := norm_le_of_norm_le_off_finite hU hF (hf.sub hg) (C := 0) (fun y hy hyF => by simp [h y hy hyF]) x hx
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
end

theorem mem_chartTargetOver_compl_of_not_mem_image {S : Finset X} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hxF : x ∉ 𝒜.chart a '' (↑S : Set X)) : x ∈ 𝒜.chartTargetOver (↑S)ᶜ a :=
  ⟨hx, fun hS => hxF ⟨_, hS, (𝒜.chart a).right_inv hx⟩⟩

theorem eqOn_chartTarget_of_eqOn_chartTargetOver_compl {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Finset X} {a : Fin 𝒜.numCharts}
    {f g : RealFourSpace → W} (hf : ContinuousOn f (𝒜.chartTarget a)) (hg : ContinuousOn g (𝒜.chartTarget a))
    (h : ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, f x = g x) : ∀ x ∈ 𝒜.chartTarget a, f x = g x :=
  eqOn_of_eqOn_off_finite (isOpen_chartTarget a) ((S.finite_toSet).image _) hf hg fun x hx hxF => h x (mem_chartTargetOver_compl_of_not_mem_image hx hxF)

variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem tendstoModGaugeOffFinite_cut [Fact TendstoSmoothLocallyProperties] [Fact HasSmoothSectionCalculus] {ι : Type} {l : Ultrafilter ι} {B : LiftedPrincipalBundle P 𝒜}
    {M : ℝ → CompatibleMetric B} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
    {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (h : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g) :
    TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' ⟨c'.potential, 𝒜.indicatorTarget c'.matterField⟩ S g :=
  ⟨h.tendsto_time, isSmoothConfiguration_indicatorTarget h.limit_isConfiguration, h.eventuallyUnitary, h.tendsto_potential, fun a => tendstoSmoothLocally_of_eqOn_limit (h.tendsto_matterField a) fun _ hx => indicatorTarget_of_mem hx.1, h.tendsto_transition⟩

end LimitOfSolutions
end MonopoleEquations
