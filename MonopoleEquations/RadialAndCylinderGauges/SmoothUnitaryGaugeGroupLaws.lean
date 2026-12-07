import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeEquivalentConfigurations
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem fieldSpace_ext {v w : FieldSpace} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem eq_of_potential_components_eq (m : WarpedMetric) (c c' : ℂ → FieldSpace) (z z' : ℂ) (hσ : m.logConformalFactor z = m.logConformalFactor z')
    (ht : potentialRe m c z = potentialRe m c' z') (hh : potentialIm m c z = potentialIm m c' z') (h1 : firstFiberPotential c z = firstFiberPotential c' z')
    (h3 : secondFiberPotential c z = secondFiberPotential c' z') (hp : spinorField c z = spinorField c' z') : c z = c' z' := by
  have hne : Real.exp (m.logConformalFactor z') ≠ 0 := (Real.exp_pos _).ne'
  refine fieldSpace_ext (PiLp.ext fun i => ?_) hp
  fin_cases i
  · simp only [potentialRe, hσ] at ht
    exact smul_right_injective _ hne ht
  · exact h1
  · simp only [potentialIm, hσ] at hh
    exact smul_right_injective _ hne hh
  · exact h3

theorem quaternionMul_groupAction_comm (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) := by
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this.symm

theorem norm_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have h : ‖bifundamentalDoubletFirstRep.groupAction g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_left,
      ← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, Unitary.star_mul_self_of_mem hg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem cotangentTensorMap_leftRightMulCLM_one_apply (h : GaugeAmbientAlgebra 2 2) (w : CotangentTensor GaugeAlgebra) (i : Fin 4) :
    pullbackTensorMap (leftRightMulCLM (star 1) (star 1)) (InfinitesimalGaugeAlgebra.adjointAction h) w i = InfinitesimalGaugeAlgebra.adjointAction h (w i) := by
  simp only [pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, piLpProj_apply, LeftRightQuaternionMul.leftRightMulCLM_single_apply, star_one, leftRightMulMatrix_one]
  simp

theorem fieldSymmetryAction_one_one_fst (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) : (fieldSymmetryAction (1, 1, h) v).fst i = InfinitesimalGaugeAlgebra.adjointAction h (v.fst i) :=
  cotangentTensorMap_leftRightMulCLM_one_apply h v.fst i

theorem fieldSymmetryAction_one_one_snd (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : (fieldSymmetryAction (1, 1, h) v).snd = bifundamentalDoubletFirstRep.groupAction h v.snd := by
  show bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction h v.snd) = _
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

theorem isSmoothUnitaryGauge_const {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (U : Set ℂ) : IsSmoothUnitaryGauge U (fun _ => h) :=
  ⟨contDiffOn_const, fun _ _ => hh⟩

theorem isSmoothUnitaryGauge_mul {U : Set ℂ} {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hh : IsSmoothUnitaryGauge U h) : IsSmoothUnitaryGauge U (g * h) :=
  ⟨hg.contDiffOn.mul hh.contDiffOn, fun z hz => Submonoid.mul_mem _ (hg.mem_unitary z hz) (hh.mem_unitary z hz)⟩

theorem isSmoothUnitaryGauge_star {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) : IsSmoothUnitaryGauge U (fun z => star (g z)) :=
  ⟨(QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hg.contDiffOn,
    fun z hz => Unitary.star_mem (hg.mem_unitary z hz)⟩

theorem isSmoothUnitaryGauge_comp_add_const {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge Set.univ g) (p : ℂ) : IsSmoothUnitaryGauge Set.univ (fun z => g (z + p)) :=
  ⟨((contDiffOn_univ.1 hg.contDiffOn).comp (contDiff_id.add contDiff_const)).contDiffOn,
    fun z _ => hg.mem_unitary _ trivial⟩

variable [Fact GaugeActionCoordFormulas]

theorem gaugeAction_const {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) : planarGaugeAction m (fun _ => h) c z = fieldSymmetryAction (1, 1, h) (c z) := by
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) m Set.univ hm (fun _ => h) (isSmoothUnitaryGauge_const hh _) c hc.contDiffOn
  obtain ⟨ht, hh', h1, h3, hp, -⟩ := hz z trivial
  have hd0 : derivAlongReal (fun _ : ℂ => h) z = 0 := by simp [derivAlongReal]
  have hd2 : derivAlongImag (fun _ : ℂ => h) z = 0 := by simp [derivAlongImag]
  rw [hd0, zero_mul, map_zero, sub_zero] at ht
  rw [hd2, zero_mul, map_zero, sub_zero] at hh'
  refine eq_of_potential_components_eq m (planarGaugeAction m (fun _ => h) c) (fun y => fieldSymmetryAction (1, 1, h) (c y)) z z rfl ?_ ?_ ?_ ?_ ?_
  · rw [ht]; simp only [potentialRe, fieldSymmetryAction_one_one_fst, map_smul]
  · rw [hh']; simp only [potentialIm, fieldSymmetryAction_one_one_fst, map_smul]
  · rw [h1]; simp only [firstFiberPotential, fieldSymmetryAction_one_one_fst]
  · rw [h3]; simp only [secondFiberPotential, fieldSymmetryAction_one_one_fst]
  · rw [hp]; simp only [spinorField, fieldSymmetryAction_one_one_snd]

theorem gaugeAction_comp_add_const {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) (p : ℂ) (hp : ∀ w, m.logConformalFactor (w + p) = m.logConformalFactor w)
    {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge Set.univ g) {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (w : ℂ) :
    planarGaugeAction m (fun x => g (x + p)) (fun x => c (x + p)) w = planarGaugeAction m g c (w + p) := by
  have hcT : ContDiff ℝ ∞ (fun x => c (x + p)) := hc.comp (contDiff_id.add contDiff_const)
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) m Set.univ hm g hg c hc.contDiffOn
  obtain ⟨ht, hh, h1, h3, hph, -⟩ := hz (w + p) trivial
  obtain ⟨-, -, -, hz'⟩ := (Fact.out : GaugeActionCoordFormulas) m Set.univ hm _ (isSmoothUnitaryGauge_comp_add_const hg p) _ hcT.contDiffOn
  obtain ⟨ht', hh', h1', h3', hph', -⟩ := hz' w trivial
  have edt : derivAlongReal (fun x => g (x + p)) w = derivAlongReal g (w + p) := by simp only [derivAlongReal, fderiv_comp_add_right]
  have edh : derivAlongImag (fun x => g (x + p)) w = derivAlongImag g (w + p) := by simp only [derivAlongImag, fderiv_comp_add_right]
  have eAt : potentialRe m (fun x => c (x + p)) w = potentialRe m c (w + p) := by simp only [potentialRe, hp]
  have eAh : potentialIm m (fun x => c (x + p)) w = potentialIm m c (w + p) := by simp only [potentialIm, hp]
  refine eq_of_potential_components_eq m _ (planarGaugeAction m g c) w (w + p) (hp w).symm ?_ ?_ ?_ ?_ ?_
  · rw [ht', ht, edt, eAt]
  · rw [hh', hh, edh, eAh]
  · rw [h1', h1]; rfl
  · rw [h3', h3]; rfl
  · rw [hph', hph]; rfl

theorem gaugeAction_mul {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge Set.univ g)
    (hh : IsSmoothUnitaryGauge Set.univ h) {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) :
    planarGaugeAction m (g * h) c z = planarGaugeAction m g (planarGaugeAction m h c) z :=
  ((Fact.out : GaugeActionCoordFormulas) m Set.univ hm g hg c hc.contDiffOn).2.1 h hh z trivial

theorem gaugeAction_one {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) :
    planarGaugeAction m 1 c z = c z :=
  ((Fact.out : GaugeActionCoordFormulas) m Set.univ hm 1 (isSmoothUnitaryGauge_const (one_mem _) _) c hc.contDiffOn).2.2.1 z trivial

theorem spinorField_gaugeAction {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge Set.univ g)
    {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) : spinorField (planarGaugeAction m g c) z = bifundamentalDoubletFirstRep.groupAction (g z) (spinorField c z) :=
  (((Fact.out : GaugeActionCoordFormulas) m Set.univ hm g hg c hc.contDiffOn).2.2.2 z trivial).2.2.2.2.1

end GaugeEquivalentConfigurations
end MonopoleEquations
