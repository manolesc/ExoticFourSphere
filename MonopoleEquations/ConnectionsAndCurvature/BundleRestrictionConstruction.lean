import MonopoleEquations.ConnectionsAndCurvature.BundleRestrictionMerge
open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace BundleRestriction
variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}

theorem isIneffectiveCentral_restrict_of_isSubrepresentation (hS : IsSubrepresentation P' P σ ι ρ) {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) : P'.IsIneffectiveCentral (SpinGaugeMonoid.restrict σ z) := by
  have hinj : Function.Injective ι := fun v w h => by rw [← hS.proj_incl v, ← hS.proj_incl w, h]
  refine ⟨spinGaugeMonoid_restrict_mem_unitary hz.1, fun k' => ?_, hz.2.2.1, ?_, ?_⟩
  · rw [← restrict_mergeSpinGaugeAlongRestriction hS.injective_factorIndex k' 1, ← spinGaugeMonoid_restrict_mul, hz.2.1, spinGaugeMonoid_restrict_mul]
  · ext v; apply hinj
    show ι (P'.quaternionMul z.1 (P'.groupAction (GaugeAmbientAlgebra.restrict σ z.2.2) v)) = ι v
    rw [← hS.quaternionMul_incl, ← hS.groupAction_incl]
    have := congrArg (fun L : V →L[ℝ] V => L (ι v)) hz.2.2.2.1
    simpa [QuaternionicRepresentation.positiveAction] using this
  · ext v; apply hinj
    show ι (P'.quaternionMul z.2.1 (P'.groupAction (GaugeAmbientAlgebra.restrict σ z.2.2) v)) = ι v
    rw [← hS.quaternionMul_incl, ← hS.groupAction_incl]
    have := congrArg (fun L : V →L[ℝ] V => L (ι v)) hz.2.2.2.2
    simpa [QuaternionicRepresentation.negativeAction] using this

theorem isIneffectiveCentral_one (hV : P.IsQuaternionicUnitary) (hT : leftRightMulCLM 1 1 = 1) : P.IsIneffectiveCentral 1 :=
  ⟨one_mem _, fun k => by rw [one_mul, mul_one], hT, by simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one, hV.groupAction_one],
    by simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one, hV.groupAction_one]⟩

theorem mul_right_cancel_of_mem_unitary {M : Type} [Monoid M] [StarMul M] {a b u : M} (hu : u ∈ unitary M)
    (h : a * u = b * u) : a = b := by
  have := congrArg (· * star u) h
  simpa only [mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one] using this

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isOpen_overlap (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

def restrictBundle (hS : IsSubrepresentation P' P σ ι ρ) (B : LiftedPrincipalBundle P 𝒜) : LiftedPrincipalBundle P' 𝒜 where
  liftedTransition a b x := SpinGaugeMonoid.restrict σ (B.liftedTransition a b x)
  contDiffOn_liftedTransition a b := contDiff_spinGaugeMonoid_restrict.comp_contDiffOn (B.contDiffOn_liftedTransition a b)
  liftedTransition_mem_unitary a b x hx := spinGaugeMonoid_restrict_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  exists_isIneffectiveCentral_mul_eq a b c x hx := by
    obtain ⟨z, hz, h⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    exact ⟨SpinGaugeMonoid.restrict σ z, isIneffectiveCentral_restrict_of_isSubrepresentation hS hz, h.mono fun y hy => by rw [← spinGaugeMonoid_restrict_mul, ← spinGaugeMonoid_restrict_mul, hy]⟩

theorem leftRightMulCLM_one_one_of_hasCocycleDefectIn {B' : LiftedPrincipalBundle P' 𝒜} (hT : B'.HasCocycleDefectIn {1}) {a b c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) : leftRightMulCLM (1 : ℍ) 1 = 1 := by
  obtain ⟨z, hz, h⟩ := B'.exists_isIneffectiveCentral_mul_eq a b c x hx
  obtain ⟨w, hw, e⟩ := hT a b c x hx
  rw [Set.mem_singleton_iff.1 hw, one_mul, h.self_of_nhds] at e
  have hu : B'.liftedTransition a c x ∈ unitary (SpinGaugeMonoid r s') := B'.liftedTransition_mem_unitary a c x hx.2
  have : z = 1 := mul_right_cancel_of_mem_unitary hu (by rw [e, one_mul])
  subst this; exact hz.2.2.1

def extendBundleByOne (hV : P.IsQuaternionicUnitary) (B' : LiftedPrincipalBundle P' 𝒜) (hT : B'.HasCocycleDefectIn {1}) : LiftedPrincipalBundle P 𝒜 where
  liftedTransition a b x := mergeSpinGaugeAlongRestriction σ (B'.liftedTransition a b x) 1
  contDiffOn_liftedTransition a b := contDiff_mergeSpinGaugeAlongRestriction.comp_contDiffOn ((B'.contDiffOn_liftedTransition a b).prodMk contDiffOn_const)
  liftedTransition_mem_unitary a b x hx := mergeSpinGaugeAlongRestriction_mem_unitary (B'.liftedTransition_mem_unitary a b x hx) (one_mem _)
  exists_isIneffectiveCentral_mul_eq a b c x hx := by
    refine ⟨1, isIneffectiveCentral_one hV (leftRightMulCLM_one_one_of_hasCocycleDefectIn hT hx), ?_⟩
    filter_upwards [((isOpen_overlap 𝒜 a b).inter (isOpen_overlap 𝒜 a c)).mem_nhds hx] with y hy
    obtain ⟨w, hw, e⟩ := hT a b c y hy
    rw [Set.mem_singleton_iff.1 hw, one_mul] at e
    rw [one_mul, ← mergeSpinGaugeAlongRestriction_mul, e, one_mul]

theorem isRestriction_extendBundleByOne (hS : IsSubrepresentation P' P σ ι ρ) (hV : P.IsQuaternionicUnitary) (B' : LiftedPrincipalBundle P' 𝒜) (hT : B'.HasCocycleDefectIn {1}) :
    IsRestriction σ (extendBundleByOne (σ := σ) hV B' hT) B' := fun _ _ _ => (restrict_mergeSpinGaugeAlongRestriction hS.injective_factorIndex _ _).symm

theorem hasCocycleDefectIn_one_extendBundleByOne (hV : P.IsQuaternionicUnitary) (B' : LiftedPrincipalBundle P' 𝒜) (hT : B'.HasCocycleDefectIn {1}) :
    (extendBundleByOne (σ := σ) hV B' hT).HasCocycleDefectIn {1} := by
  intro a b c x hx
  obtain ⟨w, hw, e⟩ := hT a b c x hx
  rw [Set.mem_singleton_iff.1 hw, one_mul] at e
  refine ⟨1, rfl, ?_⟩
  show mergeSpinGaugeAlongRestriction σ (B'.liftedTransition a b x) 1 * mergeSpinGaugeAlongRestriction σ (B'.liftedTransition b c (𝒜.transition a b x)) 1 = 1 * mergeSpinGaugeAlongRestriction σ (B'.liftedTransition a c x) 1
  rw [← mergeSpinGaugeAlongRestriction_mul, e, one_mul, one_mul]

theorem extendBundleByOne_liftedTransition_eq_one_of_not_mem_range (hV : P.IsQuaternionicUnitary) (B' : LiftedPrincipalBundle P' 𝒜) (hT : B'.HasCocycleDefectIn {1}) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (c : Fin s) (hc : c ∉ Set.range σ) : ((extendBundleByOne (σ := σ) hV B' hT).liftedTransition a b x).2.2.2 c = 1 :=
  mergeAmbientAlongRestriction_snd_of_not_mem_range hc

variable {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜}

theorem frameChange_eq_of_isRestriction (h : IsRestriction σ B B') (a b : Fin 𝒜.numCharts) : SpinGaugeMonoid.frameChange (B'.liftedTransition a b) = SpinGaugeMonoid.frameChange (B.liftedTransition a b) := by
  funext x; simp only [SpinGaugeMonoid.frameChange, h a b x]; rfl

def restrictMetric (h : IsRestriction σ B B') (M : CompatibleMetric B) : CompatibleMetric B' where
  frame := M.frame
  frame_isSmoothOn := M.frame_isSmoothOn
  isTransition a b := ⟨by rw [frameChange_eq_of_isRestriction h a b]; exact (M.isTransition a b).isLocalIsometry, B'.contDiffOn_liftedTransition a b, B'.liftedTransition_mem_unitary a b⟩

def extendMetric (h : IsRestriction σ B B') (M' : CompatibleMetric B') : CompatibleMetric B where
  frame := M'.frame
  frame_isSmoothOn := M'.frame_isSmoothOn
  isTransition a b := ⟨by rw [← frameChange_eq_of_isRestriction h a b]; exact (M'.isTransition a b).isLocalIsometry, B.contDiffOn_liftedTransition a b, B.liftedTransition_mem_unitary a b⟩

theorem hasCocycleDefectIn_one_of_isRestriction (h : IsRestriction σ B B') (hT : B.HasCocycleDefectIn {1}) : B'.HasCocycleDefectIn {1} := by
  intro a b c x hx
  obtain ⟨z, hz, e⟩ := hT a b c x hx
  refine ⟨SpinGaugeMonoid.restrict σ z, by rw [Set.mem_singleton_iff.1 hz]; rfl, ?_⟩
  rw [h, h, h, ← spinGaugeMonoid_restrict_mul, ← spinGaugeMonoid_restrict_mul, e]

theorem gaugeEquivalentOffFinite_of_isRestriction {B₁ : LiftedPrincipalBundle P 𝒜} {B₁' : LiftedPrincipalBundle P' 𝒜} (h : IsRestriction σ B B') (h₁ : IsRestriction σ B₁ B₁')
    (hO : GaugeEquivalentOffFinite B B₁) : GaugeEquivalentOffFinite B' B₁' := by
  obtain ⟨hsib, S, g, hg, he⟩ := hO
  refine ⟨fun a b x hx => ?_, S, fun a x => GaugeAmbientAlgebra.restrict σ (g a x),
    fun a => ⟨contDiff_gaugeAmbientAlgebra_restrict.comp_contDiffOn (hg a).1, fun x hx => gaugeAmbientAlgebra_restrict_mem_unitary ((hg a).2 x hx)⟩,
    fun a b x hx => ?_⟩
  · rw [h, h₁]; exact hsib a b x hx
  · have e := congrArg (GaugeAmbientAlgebra.restrict σ) (he a b x hx)
    rw [gaugeAmbientAlgebra_restrict_mul, gaugeAmbientAlgebra_restrict_mul] at e
    show GaugeAmbientAlgebra.restrict σ (g a x) * (B'.liftedTransition a b x).2.2 = (B₁'.liftedTransition a b x).2.2 * _
    rw [h, h₁]; exact e

end BundleRestriction
end MonopoleEquations
