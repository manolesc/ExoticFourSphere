import MonopoleEquations.RadialAndCylinderGauges.EquivariantEvaluationFormulas
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeActionFormulas
open PlanarFieldEquations
attribute [local instance] continuousSMul_equationSpace

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  have h : planeComplexCoord = fun x : RealFourSpace => (x 0 : ℂ) + (x 2 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [h]
  have h0 : ContDiff ℝ ∞ fun x : RealFourSpace => x 0 := (contDiff_piLp (p := 2)).1 contDiff_id 0
  have h2 : ContDiff ℝ ∞ fun x : RealFourSpace => x 2 := (contDiff_piLp (p := 2)).1 contDiff_id 2
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)

theorem isOpen_complexCoord_preimage {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) : IsOpen (planeComplexCoord ⁻¹' U) :=
  hm.isOpen.preimage contDiff_complexCoord.continuous

theorem complexEmbedding_mem_preimage {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by
  simp [Set.mem_preimage, complexCoord_complexEmbedding, hz]

theorem directionalDeriv_comp_complexCoord [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (f : ℂ → A) {z : ℂ} (hz : z ∈ U) (hf : DifferentiableAt ℝ f z) :
    m.orthonormalFrame.directionalDeriv 0 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongReal f z ∧
    m.orthonormalFrame.directionalDeriv 1 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 ∧
    m.orthonormalFrame.directionalDeriv 2 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongImag f z ∧
    m.orthonormalFrame.directionalDeriv 3 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 := by
  have hW := ((Fact.out : WarpedFrameFormulas) m U hm).2.2.2 (complexEmbedding z) (by rw [complexCoord_complexEmbedding]; exact hz)
  have := hW.2.2.1 A f (by rw [complexCoord_complexEmbedding]; exact hf)
  rw [complexCoord_complexEmbedding] at this
  exact this

def gaugeDerivTerm (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : Fin 4 → GaugeAmbientAlgebra 2 2 :=
  ![Real.exp (-m.logConformalFactor z) • derivAlongReal g z, 0, Real.exp (-m.logConformalFactor z) • derivAlongImag g z, 0]

theorem gaugeAction_fst_directionalDeriv (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) (i : Fin 4) :
    (planarGaugeAction m g c z).fst i = InfinitesimalGaugeAlgebra.adjointAction (g z) ((c z).fst i) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (m.orthonormalFrame.directionalDeriv i (fun x => g (planeComplexCoord x)) (complexEmbedding z) * star (g z)) := by
  simp [planarGaugeAction, gaugeTransform, liftedPotential, complexCoord_complexEmbedding]

theorem gaugeAction_snd (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    (planarGaugeAction m g c z).snd = bifundamentalDoubletFirstRep.groupAction (g z) (c z).snd := rfl

theorem gaugeAction_fst [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace)
    {z : ℂ} (hz : z ∈ U) (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    (planarGaugeAction m g c z).fst i = InfinitesimalGaugeAlgebra.adjointAction (g z) ((c z).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugeDerivTerm m g z i * star (g z)) := by
  rw [gaugeAction_fst_directionalDeriv]
  obtain ⟨h0, h1, h2, h3⟩ := directionalDeriv_comp_complexCoord hm g hz hg
  fin_cases i <;> simp [gaugeDerivTerm, h0, h1, h2, h3]

theorem contDiffOn_of_fst_snd {f : ℂ → FieldSpace} {U : Set ℂ} (h0 : ∀ i, ContDiffOn ℝ ∞ (fun z => (f z).fst i) U)
    (h1 : ContDiffOn ℝ ∞ (fun z => (f z).snd) U) : ContDiffOn ℝ ∞ f U := by
  have e : f = fun z => (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm ((f z).fst, (f z).snd) := rfl
  rw [e]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn
    ((contDiffOn_piLp (p := 2)).2 h0 |>.prodMk h1)

theorem contDiffOn_fst_apply {c : ℂ → FieldSpace} {U : Set ℂ} (hc : ContDiffOn ℝ ∞ c U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (c z).fst i) U :=
  (contDiffOn_piLp (p := 2)).1 ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc) i

theorem contDiffOn_field_snd {c : ℂ → FieldSpace} {U : Set ℂ} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun z => (c z).snd) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem contDiffOn_derivAlongReal_and_derivAlongImag {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (derivAlongReal f) U ∧ ContDiffOn ℝ ∞ (derivAlongImag f) U := by
  have h := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact ⟨h.clm_apply contDiffOn_const, h.clm_apply contDiffOn_const⟩

theorem contDiffOn_gaugeDerivTerm {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => gaugeDerivTerm m g z i) U := by
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp (-m.logConformalFactor z)) U :=
    Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor.neg
  have hd := contDiffOn_derivAlongReal_and_derivAlongImag hm.isOpen hg
  fin_cases i
  · exact he.smul hd.1
  · exact contDiffOn_const
  · exact he.smul hd.2
  · exact contDiffOn_const

theorem contDiffOn_gaugeAction [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (planarGaugeAction m g c) U := by
  have hAd : ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.adjointAction (g z)) U := InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg.contDiffOn
  have hst : ContDiffOn ℝ ∞ (fun z => star (g z)) U :=
    GaugeAlgebraBracketFormulas.starCLM.contDiff.comp_contDiffOn hg.contDiffOn
  refine contDiffOn_of_fst_snd (fun i => ?_) ?_
  · refine ContDiffOn.congr ?_ fun z hz => gaugeAction_fst hm c hz
      ((hg.contDiffOn.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)) i
    exact (hAd.clm_apply (contDiffOn_fst_apply hc i)).sub
      (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ((contDiffOn_gaugeDerivTerm hm hg.contDiffOn i).mul hst))
  · exact (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_field_snd hc)

theorem fieldSpace_ext {x y : FieldSpace} (h0 : ∀ i, x.fst i = y.fst i) (h1 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h0) h1)

theorem gaugeAction_one (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : planarGaugeAction m 1 c z = c z := by
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [gaugeAction_fst_directionalDeriv]
    simp [Frame.directionalDeriv, InfinitesimalGaugeAlgebra.adjointAction_one]
  · rw [gaugeAction_snd]; simp [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]

theorem isTransition_and_transitionPotential_eq_gaugeTransform [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) :
    IsTransition m.orthonormalFrame (planeComplexCoord ⁻¹' U) m.orthonormalFrame (planeComplexCoord ⁻¹' U) id (fun x => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord x))) ∧
      ∀ A : GaugePotential 2 2, transitionPotential m.orthonormalFrame id (fun x => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord x))) A = gaugeTransform m.orthonormalFrame (fun x => g (planeComplexCoord x)) A :=
  (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition ((Fact.out : WarpedFrameFormulas) m U hm).1
    (hg.contDiffOn.comp contDiff_complexCoord.contDiffOn fun _ hx => hx) fun x hx => hg.mem_unitary _ hx

theorem isSmoothUnitaryGauge_mul {U : Set ℂ} {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hh : IsSmoothUnitaryGauge U h) : IsSmoothUnitaryGauge U (g * h) :=
  ⟨hg.contDiffOn.mul hh.contDiffOn, fun z hz => mul_mem (hg.mem_unitary z hz) (hh.mem_unitary z hz)⟩

theorem gaugeAction_mul [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g h : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (hh : IsSmoothUnitaryGauge U h) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) :
    planarGaugeAction m (g * h) c z = planarGaugeAction m g (planarGaugeAction m h c) z := by
  have hG := isTransition_and_transitionPotential_eq_gaugeTransform hm hg
  have hH := isTransition_and_transitionPotential_eq_gaugeTransform hm hh
  have hGH := isTransition_and_transitionPotential_eq_gaugeTransform hm (isSmoothUnitaryGauge_mul hg hh)
  have hc := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp hG.1 hH.1).2 (liftedPotential c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  have hk : (fun x => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord x)) * ((1 : ℍ), (1 : ℍ), h (planeComplexCoord (id x)))) =
      fun x => ((1 : ℍ), (1 : ℍ), (g * h) (planeComplexCoord x)) := by
    funext x; simp
  rw [hk, hG.2, hH.2, show (id ∘ id : RealFourSpace → RealFourSpace) = id from rfl, hGH.2] at hc
  have hL := ((Fact.out : InvariantUnderFiberTranslations) m 0 c c 0 0).2.2.2.2.2.2.1 h
  refine congrArg₂ (fun a b => (WithLp.toLp 2 (a, b) : FieldSpace)) ?_ ?_
  · change gaugeTransform m.orthonormalFrame (fun x => (g * h) (planeComplexCoord x)) (liftedPotential c) (complexEmbedding z) =
      gaugeTransform m.orthonormalFrame (fun x => g (planeComplexCoord x)) (liftedPotential (planarGaugeAction m h c)) (complexEmbedding z)
    rw [← hL, hc]
  · simp [planarGaugeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]

theorem differentiableAt_of_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

theorem potentialRe_gaugeAction [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace)
    {z : ℂ} (hz : z ∈ U) (hg : DifferentiableAt ℝ g z) :
    potentialRe m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z)) := by
  unfold potentialRe
  rw [gaugeAction_fst hm c hz hg 0]
  simp [gaugeDerivTerm, smul_sub, smul_mul_assoc, map_smul, smul_smul, ← Real.exp_add]

theorem potentialIm_gaugeAction [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace)
    {z : ℂ} (hz : z ∈ U) (hg : DifferentiableAt ℝ g z) :
    potentialIm m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z)) := by
  unfold potentialIm
  rw [gaugeAction_fst hm c hz hg 2]
  simp [gaugeDerivTerm, smul_sub, smul_mul_assoc, map_smul, smul_smul, ← Real.exp_add]

theorem firstFiberPotential_gaugeAction [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace)
    {z : ℂ} (hz : z ∈ U) (hg : DifferentiableAt ℝ g z) : firstFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (firstFiberPotential c z) := by
  unfold firstFiberPotential
  rw [gaugeAction_fst hm c hz hg 1]
  simp [gaugeDerivTerm]

theorem secondFiberPotential_gaugeAction [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace)
    {z : ℂ} (hz : z ∈ U) (hg : DifferentiableAt ℝ g z) : secondFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (secondFiberPotential c z) := by
  unfold secondFiberPotential
  rw [gaugeAction_fst hm c hz hg 3]
  simp [gaugeDerivTerm]

theorem toGaugeAlgebra_ofGaugeAlgebra_deriv_mul_star {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) {z : ℂ} (hz : z ∈ U) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z))) = derivAlongReal g z * star (g z) ∧
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z))) = derivAlongImag g z * star (g z) := by
  have hd : HasFDerivAt g (fderiv ℝ g z) z := (differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz).hasFDerivAt
  have hu : ∀ᶠ y in 𝓝 z, g y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Filter.eventually_of_mem (hm.isOpen.mem_nhds hz) hg.mem_unitary
  exact ⟨InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (star_fderiv_mul_star_eq_neg_of_unitary hd hu 1).1,
    InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (star_fderiv_mul_star_eq_neg_of_unitary hd hu Complex.I).1⟩

end GaugeActionFormulas
end MonopoleEquations
