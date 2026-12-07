import MonopoleEquations.WeightedAnalysis.FibreAlgebraMultiplication
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open FibreAlgebraMul

set_option maxHeartbeats 1600000 in
theorem realizationAlgebraicIdentities [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] [Fact CovariantDerivExplicitForm] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] : RealizationAlgebraicIdentities := by
  intro D hD 𝒮 hM
  obtain ⟨⟨Lm, hLm⟩, ⟨Ls, hLs⟩, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, ⟨Lj, hLj⟩, -, -, -, hpr, heta, hst⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  have H : MkProjectionLaws := ⟨hpr, heta⟩
  obtain ⟨ht1, htm, hts, hun, -⟩ := (Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary Lm hLm
  obtain ⟨-, -, -, hpar, -, hfA, hfL, hlA, hlL⟩ := (Fact.out : TipParallelSectionProperties) D hD
  obtain ⟨hmk, hmk2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hρX, hρY, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, hnab1, -⟩ := (Fact.out : CovariantDerivExplicitForm) D hD
  have e1 : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra 1 = fibreOne := ht1
  have hso : Ls fibreOne = fibreOne := by rw [hLs, ← e1, ← hts, star_one]
  have hLg1 : Lg fibreOne = 1 := (hLg _).trans (gaugePart_fibreOne H)
  have hfnG : ∀ (g : D.FibreAlgebraSectionSpace) (z : ℂ), gaugeTransformation g z = (fibreAlgebraFunction g z).gaugePart := fun _ _ => rfl
  have hjg : ∀ x, (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra x).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra x := fun x => (hpr _ _ _ _).1
  have hpar0 : ∀ z, D.fibreAlgebraAngularTransport 0 z = 0 := fun z => by unfold CouplingPath.fibreAlgebraAngularTransport; exact map_zero _
  have hmul : ∀ g h, ∀ z ∈ originComplement, fibreAlgebraFunction (𝒮.mul g h) z = (fibreAlgebraFunction g z).mul (fibreAlgebraFunction h z) :=
    fun g h => (hM.mul_eq g h).2.2
  have injA : ∀ g h : D.FibreAlgebraSectionSpace, (∀ z ∈ originComplement, fibreAlgebraFunction g z = fibreAlgebraFunction h z) → g = h := by
    intro g h H'
    have h0 : g + (-1 : ℝ) • h = 0 := (hfA _).2.2.1 fun z hz => by
      rw [(hlA g ((-1 : ℝ) • h) 0 z).1, (hlA h h (-1) z).2, H' z hz, neg_one_smul, add_neg_cancel]
    rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  have injL : ∀ g h : D.GaugeAlgebraSectionSpace, (∀ z ∈ originComplement, gaugeAlgebraFunction g z = gaugeAlgebraFunction h z) → g = h := by
    intro g h H'
    have h0 : g + (-1 : ℝ) • h = 0 := (hfL _).2.2.1 fun z hz => by
      rw [(hlL g ((-1 : ℝ) • h) 0 z).1, (hlL h h (-1) z).2, H' z hz, neg_one_smul, add_neg_cancel]
    rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  have fone : fibreAlgebraFunction 𝒮.one = fun _ => fibreOne := by
    funext z
    simp [fibreAlgebraFunction, hM.one_eq.1, hM.one_eq.2.1, hM.one_eq.2.2, hpar0]
  have fstar : ∀ g, ∀ z ∈ originComplement, fibreAlgebraFunction (𝒮.star g) z = (fibreAlgebraFunction g z).star := by
    intro g z hz
    simp only [fibreAlgebraFunction, (hM.star_eq g).1, (hM.star_eq g).2.1, (hM.star_eq g).2.2 z hz, (hpar (limitValue g) fibreOne 0 z).2.1]
    simp only [← hLs, map_add, map_smul, hso]
  have fj : ∀ ξ, ∀ z ∈ originComplement, fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ) z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z) := by
    intro ξ z hz
    simp only [fibreAlgebraFunction, gaugeAlgebraFunction, (hM.ofInfinitesimalGauge_eq ξ).1, (hM.ofInfinitesimalGauge_eq ξ).2.1, (hM.ofInfinitesimalGauge_eq ξ).2.2 z hz, (hpar fibreOne fibreOne ξ.1.1 z).2.2.2.1,
      zero_smul, zero_add]
    simp only [← hLj, map_add, map_smul]
  have fjl : ∀ g, ∀ z ∈ originComplement, gaugeAlgebraFunction (𝒮.toInfinitesimalGauge g) z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugeTransformation g z) := by
    intro g z hz
    simp only [gaugeAlgebraFunction, gaugeTransformation, fibreAlgebraFunction, (hM.toInfinitesimalGauge_eq g).1, (hM.toInfinitesimalGauge_eq g).2 z hz, (hpar (limitValue g) fibreOne 0 z).2.2.2.2.1]
    simp only [← hLg, map_add, map_smul, hLg1, ofGaugeAlgebra_one, smul_zero, zero_add]
  have hGmul : ∀ g h, ∀ z ∈ originComplement, gaugeTransformation (𝒮.mul g h) z = gaugeTransformation g z * gaugeTransformation h z := fun g h z hz => by
    rw [hfnG, hmul g h z hz, gaugePart_mul H]; rfl
  have hone : 𝒮.one ∈ 𝒮.gaugeGroup := (hM.mem_gaugeGroup_iff _).2 ⟨hM.one_eq.1, fun z _ => ⟨by
    rw [hfnG, congrFun fone z, gaugePart_fibreOne H]; exact one_mem _, by
    rw [hfnG, congrFun fone z, gaugePart_fibreOne H, e1]⟩⟩
  have hmulG : ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup := by
    intro g hg h hh
    obtain ⟨cg, ug⟩ := (hM.mem_gaugeGroup_iff g).1 hg
    obtain ⟨ch, uh⟩ := (hM.mem_gaugeGroup_iff h).1 hh
    refine (hM.mem_gaugeGroup_iff _).2 ⟨by rw [(hM.mul_eq g h).1, cg, ch, one_mul], fun z hz => ⟨?_, ?_⟩⟩
    · rw [hGmul g h z hz]; exact mul_mem (ug z hz).1 (uh z hz).1
    · rw [hmul g h z hz, hGmul g h z hz, htm, ← (ug z hz).2, ← (uh z hz).2]
  have hstarG : ∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧
      𝒮.mul (𝒮.star g) g = 𝒮.one := by
    intro g hg
    obtain ⟨cg, ug⟩ := (hM.mem_gaugeGroup_iff g).1 hg
    have hGs : ∀ z ∈ originComplement, gaugeTransformation (𝒮.star g) z = star (gaugeTransformation g z) := fun z hz => by
      rw [hfnG, fstar g z hz, (hst _).1]; rfl
    refine ⟨(hM.mem_gaugeGroup_iff _).2 ⟨by rw [(hM.star_eq g).1, cg], fun z hz => ⟨?_, ?_⟩⟩,
      injA _ _ fun z hz => ?_, injA _ _ fun z hz => ?_⟩
    · rw [hGs z hz]; exact Unitary.star_mem (ug z hz).1
    · rw [fstar g z hz, hGs z hz, hts, ← (ug z hz).2]
    · rw [hmul _ _ z hz, fstar g z hz, congrFun fone z, (ug z hz).2]
      exact (hun _ (ug z hz).1).1
    · rw [hmul _ _ z hz, fstar g z hz, congrFun fone z, (ug z hz).2]
      exact (hun _ (ug z hz).1).2
  refine ⟨injA, fun z hz => ⟨congrFun fone z, fun g => fstar g z hz, fun ξ => fj ξ z hz,
    fun g => fjl g z hz⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hone, hmulG, hstarG, ?_⟩
  · intro ξ
    refine injL _ _ fun z hz => ?_
    rw [fjl _ z hz, hfnG, fj ξ z hz, hjg, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
  · intro g h k
    refine injA _ _ fun z hz => ?_
    rw [hmul _ _ z hz, hmul _ _ z hz, hmul _ _ z hz, hmul _ _ z hz, fibreAlgebra_mul_assoc H]
  · intro g
    exact ⟨injA _ _ fun z hz => by rw [hmul _ _ z hz, congrFun fone z, fibreOne_mul H],
      injA _ _ fun z hz => by rw [hmul _ _ z hz, congrFun fone z, mul_fibreOne H]⟩
  · refine ⟨fun u => rapidEquivariantSubmodule_ext _ _ fun z hz => ?_, fun y => rapidEquivariantSubmodule_ext _ _ fun z hz => ?_,
      fun ξ => injL _ _ fun z hz => ?_⟩
    · rw [hM.configAction_apply _ _ z hz, congrFun fone z, actOnConfig_fibreOne H hρX hmk2]
    · rw [hM.equationAction_apply _ _ z hz, congrFun fone z, actOnEquation_one H hρY]
    · rw [(hM.gaugeAlgebraAction_apply _ _).2 z hz, congrFun fone z, adjointPart_fibreOne H]; rfl
  · intro g h
    refine ⟨fun u => rapidEquivariantSubmodule_ext _ _ fun z hz => ?_, fun y => rapidEquivariantSubmodule_ext _ _ fun z hz => ?_,
      fun ξ => injL _ _ fun z hz => ?_⟩
    · rw [hM.configAction_apply _ _ z hz, hM.configAction_apply _ _ z hz, hM.configAction_apply _ _ z hz, hmul g h z hz, actOnConfig_mul H hρX hmk]
    · rw [hM.equationAction_apply _ _ z hz, hM.equationAction_apply _ _ z hz, hM.equationAction_apply _ _ z hz, hmul g h z hz, actOnEquation_mul H hρY]
    · rw [(hM.gaugeAlgebraAction_apply _ _).2 z hz, (hM.gaugeAlgebraAction_apply _ _).2 z hz, (hM.gaugeAlgebraAction_apply _ _).2 z hz, hmul g h z hz, adjointPart_mul H]; rfl
  · intro ξ
    refine rapidEquivariantSubmodule_ext _ _ fun z hz => ?_
    rw [hM.sliceAction_apply _ _ z hz, congrFun fone z, adjointPart_fibreOne H]; rfl
  · intro g h ξ
    refine rapidEquivariantSubmodule_ext _ _ fun z hz => ?_
    rw [hM.sliceAction_apply _ _ z hz, hM.sliceAction_apply _ _ z hz, hM.sliceAction_apply _ _ z hz, hmul g h z hz, adjointPart_mul H]; rfl
  · intro t
    refine rapidEquivariantSubmodule_ext _ _ fun z hz => ?_
    rw [hM.covariantDerivative_apply t 𝒮.one z hz, hM.one_eq.1, fone]
    exact hnab1 t z hz
  · intro g hg
    obtain ⟨-, ug⟩ := (hM.mem_gaugeGroup_iff g).1 hg
    refine ⟨⟨?_, fun z hz => (ug z hz).1⟩, fun h _ z hz => hGmul g h z hz⟩
    have e : gaugeTransformation g = fun z => Lg (fibreAlgebraFunction g z) := funext fun z => (hLg _).symm
    rw [e]
    exact Lg.contDiff.comp_contDiffOn (hfA g).1.contDiffOn

instance instFactRealizationAlgebraicIdentities
    [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] [Fact CovariantDerivExplicitForm] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] : Fact RealizationAlgebraicIdentities :=
  ⟨realizationAlgebraicIdentities⟩

end MonopoleEquations
