import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionGluing

variable {r s : ℕ}

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem transitionPotential_zero (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (x : RealFourSpace) :
    transitionPotential e ψ k 0 x =
      WithLp.toLp 2 fun i => -InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)) := by
  simp [transitionPotential, gaugeTransform, pullbackPotential]

theorem contDiffOn_transitionPotential_zero {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (he : e.IsSmoothOn U) (hk : ContDiffOn ℝ ∞ k U) : ContDiffOn ℝ ∞ (transitionPotential e ψ k 0) U := by
  have hg : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) U := by
    have : SpinGaugeMonoid.gaugePart k = fun x => (k x).2.2 := rfl
    rw [this]; exact (contDiff_snd.comp contDiff_snd).comp_contDiffOn hk
  have hd : ∀ i, ContDiffOn ℝ ∞ (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k)) U := fun i => he.contDiffOn_directionalDeriv hg i
  have hs : ContDiffOn ℝ ∞ (fun x => star (SpinGaugeMonoid.gaugePart k x)) U :=
    (starCLM (r := r) (s := s)).contDiff.comp_contDiffOn hg
  have : transitionPotential e ψ k 0 = fun x => (WithLp.toLp 2
      fun i => -InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)) : CotangentTensor (InfinitesimalGaugeAlgebra r s)) := by
    funext x; exact transitionPotential_zero e ψ k x
  rw [this]
  exact contDiffOn_toLp fun j =>
    ((InfinitesimalGaugeAlgebra.ofGaugeAlgebra (r := r) (s := s)).contDiff.comp_contDiffOn ((hd j).mul hs)).neg

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem mem_overlap_iff {a b : Fin 𝒜.numCharts} {x : RealFourSpace} :
    x ∈ 𝒜.overlap a b ↔ x ∈ (𝒜.chart a).target ∧ (𝒜.chart a).symm x ∈ (𝒜.chart b).source := Iff.rfl

def chartTransitionPotential (M : CompatibleMetric B) (a b : Fin 𝒜.numCharts) : GaugePotential r s := transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) 0

def gluedPotentialTerm (M : CompatibleMetric B) (χ : Fin 𝒜.numCharts → X → ℝ) (a b : Fin 𝒜.numCharts) : GaugePotential r s :=
  (𝒜.overlap a b).indicator fun x => χ b ((𝒜.chart a).symm x) • chartTransitionPotential M a b x

def gluedPotential (M : CompatibleMetric B) (χ : Fin 𝒜.numCharts → X → ℝ) : Fin 𝒜.numCharts → GaugePotential r s :=
  fun a x => ∑ b, gluedPotentialTerm M χ a b x

theorem contDiffOn_chartTransitionPotential (M : CompatibleMetric B) (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (chartTransitionPotential M a b) (𝒜.overlap a b) :=
  contDiffOn_transitionPotential_zero (M.isTransition a b).isLocalIsometry.source_smoothOn (M.isTransition a b).contDiffOn

theorem contDiffOn_gluedPotentialTerm (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ)
    (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (gluedPotentialTerm M χ a b) (𝒜.chartTarget a) := by
  have hχs : ContDiffOn ℝ ∞ (fun x => χ b ((𝒜.chart a).symm x)) (𝒜.chartTarget a) := hA.isSmooth_localize (hχ.contMDiff b) a
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxb : x ∈ 𝒜.overlap a b
  · refine ⟨𝒜.overlap a b, hA.isOpen_overlap a b, hxb, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun x => χ b ((𝒜.chart a).symm x) • chartTransitionPotential M a b x) (𝒜.overlap a b) :=
      (hχs.mono (hA.overlap_subset a b)).smul (contDiffOn_chartTransitionPotential M a b)
    refine (h1.mono Set.inter_subset_right).congr fun y hy => ?_
    simp [gluedPotentialTerm, Set.indicator_of_mem hy.2]
  · have hN : IsOpen ((𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' (tsupport (χ b))ᶜ) :=
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
        (isClosed_tsupport _).isOpen_compl
    have hxt : x ∈ (𝒜.chart a).target := hx
    refine ⟨_, hN, ⟨hxt, fun h => hxb (mem_overlap_iff.2 ⟨hxt, hχ.tsupport_subset b h⟩)⟩,
      (contDiffOn_const (c := (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)))).congr fun y hy => ?_⟩
    have h0 : χ b ((𝒜.chart a).symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2.2
    by_cases hyb : y ∈ 𝒜.overlap a b
    · simp [gluedPotentialTerm, Set.indicator_of_mem hyb, h0]
    · simp [gluedPotentialTerm, Set.indicator_of_notMem hyb]

theorem chartTransitionPotential_cocycle (hT : TransitionGroupoidLaws) (hP : P.IsQuaternionicUnitary) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) {a b c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hac : x ∈ 𝒜.overlap a c) (hab : x ∈ 𝒜.overlap a b) :
    chartTransitionPotential M a b x = chartTransitionPotential M a c x +
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a c) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x)) (chartTransitionPotential M c b (𝒜.transition a c x)) := by
  have hsub := hT.transitionPotential_sub (M.frame a) (𝒜.transition a c) (B.liftedTransition a c) (chartTransitionPotential M c b) 0 x
  simp only [Pi.zero_apply, sub_zero] at hsub
  have htr : IsTransition (M.frame a) (𝒜.overlap a c ∩ 𝒜.overlap a b) (M.frame c) (𝒜.overlap c b) (𝒜.transition a c) (B.liftedTransition a c) := by
    have h := hT.isTransition_of_subset (M.isTransition a c) ((hA.isOpen_overlap a c).inter (hA.isOpen_overlap a b))
      Set.inter_subset_left
    exact ⟨⟨h.isLocalIsometry.source_smoothOn, (M.isTransition c b).isLocalIsometry.source_smoothOn, h.isLocalIsometry.contDiffOn, fun y hy => hA.transition_mem_overlap_of_mem_inter a c b y hy,
      h.isLocalIsometry.norm_frameChange_apply, h.isLocalIsometry.fderiv_comp_frame_eq⟩, h.contDiffOn, h.mem_unitary⟩
  have hcomp := (hT.isTransition_comp_and_potential_comp htr (M.isTransition c b)).2 0 x ⟨hac, hab⟩
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a c b x ⟨hac, hab⟩
  have hker := (hT.transition_eq_of_isIneffectiveCentral (P := P) (e := M.frame a) (ψ := 𝒜.transition a b) (ψ' := 𝒜.transition c b ∘ 𝒜.transition a c)
    (k := B.liftedTransition a b) (k' := fun y => B.liftedTransition a c y * B.liftedTransition c b (𝒜.transition a c y)) hP hz hev
    (hA.transition_transition a c b x hac)).1 0
  unfold chartTransitionPotential at *
  rw [← hsub, hcomp, hker]; abel

theorem gluedPotential_eq_transitionPotential (hT : TransitionGroupoidLaws) (hP : P.IsQuaternionicUnitary) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) {χ : Fin 𝒜.numCharts → X → ℝ}
    (hχ : 𝒜.IsPartitionOfUnity χ) (a c : Fin 𝒜.numCharts) (x : RealFourSpace) (hac : x ∈ 𝒜.overlap a c) :
    gluedPotential M χ a x = transitionPotential (M.frame a) (𝒜.transition a c) (B.liftedTransition a c) (gluedPotential M χ c) x := by
  obtain ⟨hxU, hpc⟩ := mem_overlap_iff.1 hac
  have hyp : (𝒜.chart c).symm (𝒜.transition a c x) = (𝒜.chart a).symm x := (𝒜.chart c).left_inv hpc
  have hyU : 𝒜.transition a c x ∈ (𝒜.chart c).target := (𝒜.chart c).map_source hpc
  have hmem : ∀ b, 𝒜.transition a c x ∈ 𝒜.overlap c b ↔ x ∈ 𝒜.overlap a b := fun b => by
    rw [mem_overlap_iff, mem_overlap_iff, hyp]; exact ⟨fun h => ⟨hxU, h.2⟩, fun h => ⟨hyU, h.2⟩⟩
  have hsub := hT.transitionPotential_sub (M.frame a) (𝒜.transition a c) (B.liftedTransition a c) (gluedPotential M χ c) 0 x
  simp only [Pi.zero_apply, sub_zero] at hsub
  have hstar : ∀ b, gluedPotentialTerm M χ a b x = χ b ((𝒜.chart a).symm x) • chartTransitionPotential M a c x +
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a c) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x)) (gluedPotentialTerm M χ c b (𝒜.transition a c x)) := by
    intro b
    by_cases hb : x ∈ 𝒜.overlap a b
    · rw [gluedPotentialTerm, Set.indicator_of_mem hb, gluedPotentialTerm, Set.indicator_of_mem ((hmem b).2 hb), hyp,
        chartTransitionPotential_cocycle hT hP hA M hac hb, map_smul, smul_add]
    · have h0 : χ b ((𝒜.chart a).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hb (mem_overlap_iff.2 ⟨hxU, hχ.tsupport_subset b h⟩)
      rw [gluedPotentialTerm, Set.indicator_of_notMem hb, gluedPotentialTerm,
        Set.indicator_of_notMem (fun h => hb ((hmem b).1 h)), h0, zero_smul, map_zero, add_zero]
  have h2 : transitionPotential (M.frame a) (𝒜.transition a c) (B.liftedTransition a c) (gluedPotential M χ c) x = chartTransitionPotential M a c x +
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a c) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x)) (gluedPotential M χ c (𝒜.transition a c x)) := by
    rw [← hsub]; unfold chartTransitionPotential; abel
  rw [h2]
  show ∑ b, gluedPotentialTerm M χ a b x = chartTransitionPotential M a c x +
    pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a c) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x)) (∑ b, gluedPotentialTerm M χ c b (𝒜.transition a c x))
  rw [Finset.sum_congr rfl fun b _ => hstar b, Finset.sum_add_distrib, ← Finset.sum_smul,
    hχ.sum_eq_one, one_smul, map_sum]

theorem exists_connection (hA : 𝒜.IsAdmissible) (hT : TransitionGroupoidLaws) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) : ∃ A, M.IsConnection A := by
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  exact ⟨gluedPotential M χ, ⟨fun a => ContDiffOn.sum fun b _ => contDiffOn_gluedPotentialTerm hA M hχ a b,
    fun a c x hx => gluedPotential_eq_transitionPotential hT hP hA M hχ a c x hx⟩⟩
end
end ConnectionGluing

theorem existsConnection [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] : ExistsConnection := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M hP
  have hA := @Fact.out AtlasPropertiesHold _
  have hT := @Fact.out TransitionGroupoidLaws _
  exact ConnectionGluing.exists_connection (hA 𝒜) hT hP M

instance instFactExistsConnection [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] :
    Fact ExistsConnection := ⟨existsConnection⟩

end MonopoleEquations
