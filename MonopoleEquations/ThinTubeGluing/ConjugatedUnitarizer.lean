import MonopoleEquations.ThinTubeGluing.SlicedMomentMapUnitarizer
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace MomentMapSlice
open PlanarFieldEquations DeckPeriodicTubeSolutions

def conjugatedUnitarizer (Ze0 : MatterSpace → GaugeAlgebra) (p : ℍ) (h : GaugeAmbientAlgebra 2 2) (w : MatterSpace) : GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction h (Ze0 (constantFrameChange (star p) (star h) w))

theorem groupAction_conj_constantFrameChange {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (N : GaugeAmbientAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (h * N * star h) (constantFrameChange p h v) = constantFrameChange p h (bifundamentalDoubletFirstRep.groupAction N v) := by
  simp only [constantFrameChange_apply]
  rw [groupAction_quaternionMul_apply, groupAction_mul_apply, groupAction_mul_apply, ← groupAction_mul_apply (star h), Unitary.star_mul_self_of_mem hh, groupAction_one_apply]

theorem groupAction_normalizedOneAdd_adjointAction_constantFrameChange (hNN : NormalizedOneAddIsGaugeChart) {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (η0 : GaugeAlgebra) (w : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (InfinitesimalGaugeAlgebra.adjointAction h η0)) (constantFrameChange p h basePointSpinor + w) - constantFrameChange p h basePointSpinor =
      constantFrameChange p h (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η0) (basePointSpinor + constantFrameChange (star p) (star h) w) - basePointSpinor) := by
  rw [hNN.2.2.2.2 h hh η0, map_sub, ← groupAction_conj_constantFrameChange hh, map_add (constantFrameChange p h), constantFrameChange_constantFrameChange_star hp hh]

section
variable (hNN : NormalizedOneAddIsGaugeChart) {δz Kz r : ℝ} {Ze0 : MatterSpace → GaugeAlgebra}
  (hZ : ∀ w : MatterSpace, ‖w‖ < δz → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze0 w)) (basePointSpinor + w) - basePointSpinor ∈ orthogonalSlice basePointSpinor ∧ ‖Ze0 w‖ ≤ Kz * ‖w‖ ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze0 w)) (basePointSpinor + w) - basePointSpinor‖ ≤ Kz * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ < r → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (basePointSpinor + w) - basePointSpinor ∈ orthogonalSlice basePointSpinor → η = Ze0 w)
  {p : ℍ} {h : GaugeAmbientAlgebra 2 2} (hp : ‖p‖ = 1) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
include hNN hZ hp hh

theorem conjugatedUnitarizer_spec (w : MatterSpace) (hw : ‖w‖ < δz) :
    bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (conjugatedUnitarizer Ze0 p h w)) (constantFrameChange p h basePointSpinor + w) - constantFrameChange p h basePointSpinor ∈ orthogonalSlice (constantFrameChange p h basePointSpinor) ∧
    ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (conjugatedUnitarizer Ze0 p h w)) (constantFrameChange p h basePointSpinor + w) - constantFrameChange p h basePointSpinor‖ ≤ Kz * ‖w‖ ∧
    ‖conjugatedUnitarizer Ze0 p h w‖ ≤ Kz * ‖w‖ ∧
    ∀ η : GaugeAlgebra, ‖η‖ < r → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (constantFrameChange p h basePointSpinor + w) - constantFrameChange p h basePointSpinor ∈ orthogonalSlice (constantFrameChange p h basePointSpinor) →
      η = conjugatedUnitarizer Ze0 p h w := by
  have hp' : ‖star p‖ = 1 := by rw [norm_star, hp]
  have hw' : ‖constantFrameChange (star p) (star h) w‖ = ‖w‖ := norm_constantFrameChange hp' (Unitary.star_mem hh) w
  obtain ⟨h1, h2, h3, h4⟩ := hZ _ (by rwa [hw'])
  unfold conjugatedUnitarizer
  rw [groupAction_normalizedOneAdd_adjointAction_constantFrameChange hNN hp hh]
  refine ⟨(constantFrameChange_mem_orthogonalSlice_iff hp hh _ _).2 h1, by rw [norm_constantFrameChange hp hh, ← hw']; exact h3, ?_, ?_⟩
  · rw [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hh, ← hw']; exact h2
  · intro η hη hsl
    rw [← adjointAction_adjointAction_star hh η, groupAction_normalizedOneAdd_adjointAction_constantFrameChange hNN hp hh, constantFrameChange_mem_orthogonalSlice_iff hp hh] at hsl
    rw [← adjointAction_adjointAction_star hh η, h4 _ (by rwa [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (Unitary.star_mem hh)]) hsl]

theorem conjugatedUnitarizer_eq_of_constantFrameChange_eq (hKz : 0 < Kz) (hKr : Kz * δz < r) {p' : ℍ} {h' : GaugeAmbientAlgebra 2 2} (hp' : ‖p'‖ = 1)
    (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) (he : constantFrameChange p' h' basePointSpinor = constantFrameChange p h basePointSpinor) (w : MatterSpace) (hw : ‖w‖ < δz) :
    conjugatedUnitarizer Ze0 p' h' w = conjugatedUnitarizer Ze0 p h w := by
  obtain ⟨a1, -, a3, -⟩ := conjugatedUnitarizer_spec hNN hZ hp' hh' w hw
  obtain ⟨-, -, -, b4⟩ := conjugatedUnitarizer_spec hNN hZ hp hh w hw
  rw [he] at a1
  refine b4 _ (lt_of_le_of_lt a3 (lt_of_le_of_lt ?_ hKr)) a1
  exact mul_le_mul_of_nonneg_left hw.le hKz.le
end

theorem torusFrameChange_mem_unitary (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (θ : ℝ) : torusFrameChange y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := torusExp_mem_unitary hA _ _

theorem star_torusFrameChange (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (θ : ℝ) : star (torusFrameChange y θ) = torusFrameChange y (-θ) := by
  have hu := torusFrameChange_mem_unitary hA y θ
  have h1 : torusFrameChange y θ * torusFrameChange y (-θ) = 1 := by
    simp only [torusFrameChange]; rw [← torusExp_add hA, add_neg_cancel, torusExp_zero]
  calc star (torusFrameChange y θ) = star (torusFrameChange y θ) * (torusFrameChange y θ * torusFrameChange y (-θ)) := by rw [h1, mul_one]
    _ = torusFrameChange y (-θ) := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

theorem contDiffAt_constantFrameChange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℍ} {H : E → GaugeAmbientAlgebra 2 2}
    {v : E → MatterSpace} {z : E} (hP : ContDiffAt ℝ ∞ P z) (hH : ContDiffAt ℝ ∞ H z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun q => constantFrameChange (P q) (H q) (v q)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun q => bifundamentalDoubletFirstRep.quaternionMul (P q)) z := bifundamentalDoubletFirstRep.quaternionMul.contDiff.contDiffAt.comp z hP
  have h2 : ContDiffAt ℝ ∞ (fun q => bifundamentalDoubletFirstRep.groupAction (H q)) z := bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.contDiffAt.comp z hH
  exact (h1.clm_comp h2).clm_apply hv

theorem contDiffAt_conjugatedUnitarizer_torusFrameChange (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) {δz : ℝ} {Ze0 : MatterSpace → GaugeAlgebra}
    (hZs : ContDiffOn ℝ ∞ Ze0 (ball 0 δz)) {b : RealFourSpace → ℝ} (q0 : RealFourSpace × MatterSpace) (hb : ContDiffAt ℝ ∞ b q0.1)
    (hq0 : ‖q0.2‖ < δz) :
    ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => conjugatedUnitarizer Ze0 (quaternionExpJ (-(b q.1 / 2) / 2)) (torusFrameChange y (b q.1)) q.2) q0 := by
  have e : (fun q : RealFourSpace × MatterSpace => conjugatedUnitarizer Ze0 (quaternionExpJ (-(b q.1 / 2) / 2)) (torusFrameChange y (b q.1)) q.2) =
      fun q => InfinitesimalGaugeAlgebra.adjointAction (torusFrameChange y (b q.1)) (Ze0 (constantFrameChange (quaternionExpJ (-(-(b q.1 / 2) / 2))) (torusFrameChange y (-b q.1)) q.2)) := by
    funext q; simp only [conjugatedUnitarizer, star_quaternionExpJ, star_torusFrameChange hA]
  rw [e]
  have hb' : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => b q.1) q0 := hb.comp q0 contDiffAt_fst
  have hT : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => torusFrameChange y (b q.1)) q0 := (contDiff_torusExp _).contDiffAt.comp q0 hb'
  have hT' : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => torusFrameChange y (-b q.1)) q0 := (contDiff_torusExp _).contDiffAt.comp q0 hb'.neg
  have hE : ContDiffAt ℝ ∞ (fun q : RealFourSpace × MatterSpace => quaternionExpJ (-(-(b q.1 / 2) / 2))) q0 :=
    contDiff_quaternionExpJ.contDiffAt.comp q0 (((hb'.div_const 2).neg.div_const 2).neg)
  have hM := contDiffAt_constantFrameChange hE hT' contDiffAt_snd
  have hmem : constantFrameChange (quaternionExpJ (-(-(b q0.1 / 2) / 2))) (torusFrameChange y (-b q0.1)) q0.2 ∈ ball (0 : MatterSpace) δz := by
    rw [mem_ball_zero_iff, norm_constantFrameChange (norm_quaternionExpJ _) (torusFrameChange_mem_unitary hA _ _)]; exact hq0
  have hZ := (hZs.contDiffAt (isOpen_ball.mem_nhds hmem)).comp q0 hM
  exact (InfinitesimalGaugeAlgebra.contDiff_adjointAction.contDiffAt.comp q0 hT).clm_apply hZ

end MomentMapSlice
end MonopoleEquations
