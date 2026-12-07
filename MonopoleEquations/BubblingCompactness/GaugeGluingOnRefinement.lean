import MonopoleEquations.BubblingCompactness.GaugeGluingConvergenceBasic
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeGluingOnRefinement

variable {r s : ℕ}

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem contDiffOn_star {U : Set RealFourSpace} {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun x => star (h x)) U :=
  (starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hh

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨by simpa using congrArg (fun t : SpinGaugeMonoid r s => t.2.2) h.1,
    by simpa using congrArg (fun t : SpinGaugeMonoid r s => t.2.2) h.2⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X)

theorem chart_symm_transition {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2
theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2
theorem transition_transition {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x := by
  simp only [FiniteAtlas.transition, Function.comp_apply]; rw [(𝒜.chart b).left_inv hx.2]
theorem transition_self {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : 𝒜.transition a a x = x := (𝒜.chart a).right_inv hx
theorem mem_overlap_self {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : x ∈ 𝒜.overlap a a :=
  ⟨hx, (𝒜.chart a).map_target hx⟩
theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
theorem mem_chart_chartIndex_source (p : X) : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 𝒜' : FiniteAtlas X}
  {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}

def chartTargetInterSource (𝒜 𝒜' : FiniteAtlas X) (a : Fin 𝒜.numCharts) (j : Fin 𝒜'.numCharts) : Set RealFourSpace :=
  𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜'.chart j).source

theorem isOpen_chartTargetInterSource (a : Fin 𝒜.numCharts) (j : Fin 𝒜'.numCharts) : IsOpen (chartTargetInterSource 𝒜 𝒜' a j) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜'.chart j).open_source

variable (hr : 𝒜'.Refines 𝒜 τ)
include hr

theorem mem_source_of_refines {j : Fin 𝒜'.numCharts} {p : X} (hp : p ∈ (𝒜'.chart j).source) : p ∈ (𝒜.chart (τ j)).source :=
  (hr j).1 hp
theorem transition_eq_of_refines (j m : Fin 𝒜'.numCharts) : 𝒜'.transition j m = 𝒜.transition (τ j) (τ m) := by
  funext x; simp only [FiniteAtlas.transition, Function.comp_apply, (hr m).2.1, (hr j).2.2]
theorem transition_eq_chart_chart_symm_of_refines {a : Fin 𝒜.numCharts} {j : Fin 𝒜'.numCharts} (x : RealFourSpace) :
    𝒜.transition a (τ j) x = 𝒜'.chart j ((𝒜.chart a).symm x) := by
  simp only [FiniteAtlas.transition, Function.comp_apply, (hr j).2.1]
theorem transition_mem_chartTarget_and_symm_eq_of_mem {a : Fin 𝒜.numCharts} {j : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetInterSource 𝒜 𝒜' a j) :
    𝒜.transition a (τ j) x ∈ 𝒜'.chartTarget j ∧ (𝒜'.chart j).symm (𝒜.transition a (τ j) x) = (𝒜.chart a).symm x := by
  rw [transition_eq_chart_chart_symm_of_refines hr]; exact ⟨(𝒜'.chart j).map_source hx.2, (𝒜'.chart j).left_inv hx.2⟩
theorem mem_overlap_of_mem_chartTargetInterSource {a : Fin 𝒜.numCharts} {j : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetInterSource 𝒜 𝒜' a j) : x ∈ 𝒜.overlap a (τ j) :=
  ⟨hx.1, mem_source_of_refines hr hx.2⟩
theorem transition_mem_overlap_of_mem_chartTargetInterSource {a : Fin 𝒜.numCharts} {j j' : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ chartTargetInterSource 𝒜 𝒜' a j)
    (hx' : x ∈ chartTargetInterSource 𝒜 𝒜' a j') : 𝒜.transition a (τ j) x ∈ 𝒜'.overlap j j' := by
  refine ⟨(transition_mem_chartTarget_and_symm_eq_of_mem hr hx).1, ?_⟩
  show (𝒜'.chart j).symm (𝒜.transition a (τ j) x) ∈ (𝒜'.chart j').source
  rw [(transition_mem_chartTarget_and_symm_eq_of_mem hr hx).2]; exact hx'.2
theorem chartTarget_subset_of_refines (j : Fin 𝒜'.numCharts) : 𝒜'.chartTarget j ⊆ 𝒜.chartTarget (τ j) := by
  intro y hy
  have hq := (𝒜'.chart j).map_target hy
  have e : y = 𝒜'.chart j ((𝒜'.chart j).symm y) := ((𝒜'.chart j).right_inv hy).symm
  rw [e, (hr j).2.1]; exact (𝒜.chart (τ j)).map_source (mem_source_of_refines hr hq)
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 𝒜' : FiniteAtlas X} {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  (B : LiftedPrincipalBundle P 𝒜) (B' : LiftedPrincipalBundle P 𝒜')

theorem gaugePart_liftedTransition_mem_unitary {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) :=
  snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)

theorem contDiffOn_gaugePart_liftedTransition (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) (𝒜.overlap a b) :=
  (B.contDiffOn_liftedTransition a b).snd.snd

theorem exists_central_unitary_gaugePart_mul_eq {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) :
    ∃ z : GaugeAmbientAlgebra r s, z ∈ unitary (GaugeAmbientAlgebra r s) ∧ (∀ y, z * y = y * z) ∧
      SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * SpinGaugeMonoid.gaugePart (B.liftedTransition b c) (𝒜.transition a b x) = z * SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x := by
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
  refine ⟨z.2.2, snd_snd_mem_unitary hz.1, fun y => ?_, ?_⟩
  · simpa using congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz.2.1 ((1 : ℍ), (1 : ℍ), y))
  · simpa [SpinGaugeMonoid.gaugePart] using congrArg (fun t : SpinGaugeMonoid r s => t.2.2) hev.self_of_nhds

structure IsIsoFamily (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (u : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  isSmoothUnitaryOn : ∀ j, IsSmoothUnitaryOn (u j) (𝒜'.chartTarget j)
  intertwines_transition : ∀ j m, ∀ x ∈ 𝒜'.overlap j m,
    u j x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition j m) x * u m (𝒜'.transition j m x)

def chartGauge (uN un : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) (j : Fin 𝒜'.numCharts) (y : RealFourSpace) : GaugeAmbientAlgebra r s := star (uN j y) * un j y

variable {B B'} {uN un : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s}

theorem chartGauge_mul_gaugePart_eq_gaugePart_mul (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un) {j m : Fin 𝒜'.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒜'.overlap j m) : chartGauge uN un j y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) y =
      SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) y * chartGauge uN un m (𝒜'.transition j m y) := by
  have ha := (hN.isSmoothUnitaryOn j).mem_unitary y hy.1
  have ha' := (hN.isSmoothUnitaryOn m).mem_unitary _ (transition_mem_chartTarget 𝒜' hy)
  have hk : SpinGaugeMonoid.gaugePart (B'.liftedTransition j m) y = uN j y * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) y * star (uN m (𝒜'.transition j m y)) := by
    rw [hN.intertwines_transition j m y hy, mul_mul_star_cancel_of_mem_unitary ha']
  simp only [chartGauge]; rw [mul_assoc, hn.intertwines_transition j m y hy, hk]; simp only [mul_assoc, star_mul_mul_cancel_of_mem_unitary ha]

theorem chartGauge_mem_unitary (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un) {j : Fin 𝒜'.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜'.chartTarget j) :
    chartGauge uN un j y ∈ unitary (GaugeAmbientAlgebra r s) :=
  mul_mem (Unitary.star_mem ((hN.isSmoothUnitaryOn j).mem_unitary y hy)) ((hn.isSmoothUnitaryOn j).mem_unitary y hy)

theorem contDiffOn_chartGauge (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un) (j : Fin 𝒜'.numCharts) :
    ContDiffOn ℝ ∞ (chartGauge uN un j) (𝒜'.chartTarget j) :=
  (contDiffOn_star (hN.isSmoothUnitaryOn j).contDiffOn).mul (hn.isSmoothUnitaryOn j).contDiffOn

def gaugeViaChart (B : LiftedPrincipalBundle P 𝒜) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (uN un : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) (a : Fin 𝒜.numCharts)
    (j : Fin 𝒜'.numCharts) (x : RealFourSpace) : GaugeAmbientAlgebra r s :=
  SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) x * chartGauge uN un j (𝒜.transition a (τ j) x) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) x)

def gluedGauge (B : LiftedPrincipalBundle P 𝒜) (𝒜' : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (uN un : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) : 𝒜.LocalFamily (GaugeAmbientAlgebra r s) :=
  fun a x => gaugeViaChart B τ uN un a (𝒜'.chartIndex ((𝒜.chart a).symm x)) x

theorem gaugeViaChart_mul_gaugePart_eq_gaugePart_mul (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    {a b : Fin 𝒜.numCharts} {j j' : Fin 𝒜'.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hj : x ∈ chartTargetInterSource 𝒜 𝒜' a j)
    (hj' : x ∈ chartTargetInterSource 𝒜 𝒜' a j') :
    gaugeViaChart B τ uN un a j x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * gaugeViaChart B τ uN un b j' (𝒜.transition a b x) := by
  have hxj := mem_overlap_of_mem_chartTargetInterSource hr hj
  have hxj' := mem_overlap_of_mem_chartTargetInterSource hr hj'
  obtain ⟨z1, -, hz1c, c1⟩ := exists_central_unitary_gaugePart_mul_eq B ⟨hx, hxj'⟩ (c := τ j')
  obtain ⟨z2, hz2, hz2c, c2⟩ := exists_central_unitary_gaugePart_mul_eq B ⟨hxj, hxj'⟩ (c := τ j')
  have cv := chartGauge_mul_gaugePart_eq_gaugePart_mul hN hn (transition_mem_overlap_of_mem_chartTargetInterSource hr hj hj')
  rw [transition_eq_of_refines hr, transition_transition 𝒜 hxj] at cv
  have hKb : 𝒜.transition a b x ∈ 𝒜.overlap b (τ j') := by
    refine ⟨transition_mem_chartTarget 𝒜 hx, ?_⟩
    show (𝒜.chart b).symm (𝒜.transition a b x) ∈ (𝒜.chart (τ j')).source
    rw [chart_symm_transition 𝒜 hx]; exact mem_source_of_refines hr hj'.2
  unfold gaugeViaChart; rw [transition_transition 𝒜 hx]
  exact unitary_conj_mul_eq_mul_conj (gaugePart_liftedTransition_mem_unitary B hxj) (gaugePart_liftedTransition_mem_unitary B hKb) hz2 hz1c hz2c c1 c2 cv

theorem gaugeViaChart_eq_of_mem_of_mem (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    {a : Fin 𝒜.numCharts} {j j' : Fin 𝒜'.numCharts} {x : RealFourSpace} (hj : x ∈ chartTargetInterSource 𝒜 𝒜' a j) (hj' : x ∈ chartTargetInterSource 𝒜 𝒜' a j') :
    gaugeViaChart B τ uN un a j x = gaugeViaChart B τ uN un a j' x := by
  have hx := mem_overlap_self 𝒜 hj.1
  have h := gaugeViaChart_mul_gaugePart_eq_gaugePart_mul hr hN hn hx hj hj'
  obtain ⟨z, hz, hzc, c⟩ := exists_central_unitary_gaugePart_mul_eq B ⟨hx, mem_overlap_of_mem_chartTargetInterSource hr hj⟩ (c := τ j)
  rw [transition_self 𝒜 hj.1] at c h
  have hK := gaugePart_liftedTransition_mem_unitary B (mem_overlap_of_mem_chartTargetInterSource hr hj)
  have e : SpinGaugeMonoid.gaugePart (B.liftedTransition a a) x = z := by
    have := congrArg (· * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) x)) c
    simpa only [mul_mul_star_cancel_of_mem_unitary hK] using this
  rw [e, hzc] at h
  have := congrArg (· * star z) h
  simpa only [mul_mul_star_cancel_of_mem_unitary hz] using this

theorem gluedGauge_eq_gaugeViaChart (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    {a : Fin 𝒜.numCharts} {j : Fin 𝒜'.numCharts} {x : RealFourSpace} (hj : x ∈ chartTargetInterSource 𝒜 𝒜' a j) :
    gluedGauge B 𝒜' τ uN un a x = gaugeViaChart B τ uN un a j x :=
  gaugeViaChart_eq_of_mem_of_mem hr hN hn ⟨hj.1, mem_chart_chartIndex_source 𝒜' _⟩ hj

theorem gaugeViaChart_mem_unitary (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    {a : Fin 𝒜.numCharts} {j : Fin 𝒜'.numCharts} {x : RealFourSpace} (hj : x ∈ chartTargetInterSource 𝒜 𝒜' a j) :
    gaugeViaChart B τ uN un a j x ∈ unitary (GaugeAmbientAlgebra r s) :=
  mul_mem (mul_mem (gaugePart_liftedTransition_mem_unitary B (mem_overlap_of_mem_chartTargetInterSource hr hj)) (chartGauge_mem_unitary hN hn (transition_mem_chartTarget_and_symm_eq_of_mem hr hj).1))
    (Unitary.star_mem (gaugePart_liftedTransition_mem_unitary B (mem_overlap_of_mem_chartTargetInterSource hr hj)))

theorem contDiffOn_gaugeViaChart (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) (a : Fin 𝒜.numCharts) (j : Fin 𝒜'.numCharts) :
    ContDiffOn ℝ ∞ (gaugeViaChart B τ uN un a j) (chartTargetInterSource 𝒜 𝒜' a j) := by
  have hW : chartTargetInterSource 𝒜 𝒜' a j ⊆ 𝒜.overlap a (τ j) := fun x hx => mem_overlap_of_mem_chartTargetInterSource hr hx
  have hK := (contDiffOn_gaugePart_liftedTransition B a (τ j)).mono hW
  have hv : ContDiffOn ℝ ∞ (fun x => chartGauge uN un j (𝒜.transition a (τ j) x)) (chartTargetInterSource 𝒜 𝒜' a j) :=
    (contDiffOn_chartGauge hN hn j).comp ((hψ a (τ j)).mono hW) (fun x hx => (transition_mem_chartTarget_and_symm_eq_of_mem hr hx).1)
  exact (hK.mul hv).mul (contDiffOn_star hK)

theorem isGaugeTransformation_gluedGauge (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) : B.IsGaugeTransformation (gluedGauge B 𝒜' τ uN un) where
  smooth a := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    refine ⟨chartTargetInterSource 𝒜 𝒜' a (𝒜'.chartIndex ((𝒜.chart a).symm x)), isOpen_chartTargetInterSource a _, ⟨hx, mem_chart_chartIndex_source 𝒜' _⟩, ?_⟩
    exact ((contDiffOn_gaugeViaChart hr hN hn hψ a _).congr fun y hy => gluedGauge_eq_gaugeViaChart hr hN hn hy).mono inter_subset_right
  mem_unitary a x hx := gaugeViaChart_mem_unitary hr hN hn ⟨hx, mem_chart_chartIndex_source 𝒜' _⟩
  mul_gaugePart_eq a b x hx := by
    have h := gaugeViaChart_mul_gaugePart_eq_gaugePart_mul hr hN hn hx ⟨hx.1, mem_chart_chartIndex_source 𝒜' ((𝒜.chart a).symm x)⟩ ⟨hx.1, mem_chart_chartIndex_source 𝒜' ((𝒜.chart a).symm x)⟩
    simp only [gluedGauge]; rw [chart_symm_transition 𝒜 hx]; exact h

end
end GaugeGluingOnRefinement
end MonopoleEquations
