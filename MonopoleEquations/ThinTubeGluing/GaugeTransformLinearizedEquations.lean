import MonopoleEquations.ThinTubeGluing.CurrentPairingBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem one_one_mem_unitary_spinGaugeMonoid {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) :=
  Unitary.mem_iff.2 ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simp [Unitary.star_mul_self_of_mem hg])),
    Prod.ext (by simp) (Prod.ext (by simp) (by simp [Unitary.mul_star_self_of_mem hg]))⟩

theorem norm_fieldSymmetryAction_of_mem_unitary (hA : FrameChangeActionProperties) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) :
    ‖fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v‖ = ‖v‖ :=
  (hA.1 _ _ (one_one_mem_unitary_spinGaugeMonoid hg) (one_one_mem_unitary_spinGaugeMonoid hg)).2.2.2.1 v

theorem contDiffOn_zero_rhs (B : Set RealFourSpace) : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => (0 : RealFourSpace → MatterSpace → EquationSpace) p.1 p.2) (B ×ˢ univ) :=
  contDiffOn_const

theorem zero_rhs_equivariant (B : Set RealFourSpace) : ∀ x ∈ B, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v,
    (0 : RealFourSpace → MatterSpace → EquationSpace) x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) ((0 : RealFourSpace → MatterSpace → EquationSpace) x v) := by
  intros; simp

theorem fieldGaugeTransform_contDiffOn_and_sub (hOp : DeformationOperatorCalculus) {e : Frame} {B : Set RealFourSpace} (heB : e.IsSmoothOn B) {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c B) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g B) :
    ContDiffOn ℝ ∞ (fieldGaugeTransform e g c) B ∧ ∀ y ∈ B, ∀ c' : RealFourSpace → FieldSpace,
      fieldGaugeTransform e g c' y - fieldGaugeTransform e g c y = fieldSymmetryAction (1, 1, g y) (c' y - c y) := by
  have H := (hOp.2 e B 0 c heB (contDiffOn_zero_rhs B) hc (zero_rhs_equivariant B)).2.2.2.2.2 g hg
  exact ⟨H.1, fun y hy c' => (H.2.2.1 y hy).2.2 c'⟩

theorem fieldEquations_fieldGaugeTransform (hGI : OperatorsGaugeEquivariant) {e : Frame} {B : Set RealFourSpace} (heB : e.IsSmoothOn B) {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c B) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g B) {x : RealFourSpace} (hx : x ∈ B) :
    periodicFieldEquations e (fieldGaugeTransform e g c) x = equationSymmetryAction (1, 1, g x) (periodicFieldEquations e c x) :=
  (hGI e B 0 c c 0 g heB (contDiffOn_zero_rhs B) (zero_rhs_equivariant B) hc hc contDiffOn_const hg x hx).2.2.2

theorem linearizedEquations_fieldGaugeTransform (hGI : OperatorsGaugeEquivariant) {e : Frame} {B : Set RealFourSpace} (heB : e.IsSmoothOn B) {c v : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c B) (hv : ContDiffOn ℝ ∞ v B) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g B) {x : RealFourSpace}
    (hx : x ∈ B) :
    periodicLinearizedEquations e 0 (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) x = equationSymmetryAction (1, 1, g x) (periodicLinearizedEquations e 0 c v x) :=
  (hGI e B 0 c v 0 g heB (contDiffOn_zero_rhs B) (zero_rhs_equivariant B) hc hv contDiffOn_const hg x hx).2.2.1

theorem linearizedEquations_eq_sub_fderiv (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    periodicLinearizedEquations e N c v x = periodicLinearizedEquations e 0 c v x - fderiv ℝ (N x) (c x).snd (v x).snd := by
  simp [periodicLinearizedEquations]

theorem linearizedEquations_zero (e : Frame) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    periodicLinearizedEquations e 0 c v x = WithLp.toLp 2 ((bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).fst.snd,
      (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).snd) := by
  simp [periodicLinearizedEquations]

theorem deformationOperator_fst_snd (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (u : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e A Φ u x).fst.snd =
      (codiffSelfDualOperator e (adjointConnection A) (potentialPart u) x).snd - (2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (Φ x) (u x).snd := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, sub_eq_add_neg]; rfl

theorem deformationOperator_snd (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (u : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e A Φ u x).snd = bifundamentalDoubletFirstRep.chiralOperator e A (spinorPart u) x + gammaMulPotential (u x).fst (Φ x) := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, gammaMulPotential]; rfl

theorem norm_apply_le_of_opNorm_le {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : V →L[ℝ] Y) {θ : ℝ} (h : ‖L‖ ≤ θ) (φ : V) : ‖L φ‖ ≤ θ * ‖φ‖ :=
  (L.le_opNorm φ).trans (by gcongr)

theorem fderiv_add_apply {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F G : V → Y} {Φ : V} (hF : DifferentiableAt ℝ F Φ) (hG : DifferentiableAt ℝ G Φ)
    (φ : V) : fderiv ℝ (F + G) Φ φ = fderiv ℝ F Φ φ + fderiv ℝ G Φ φ := by
  rw [fderiv_add hF hG]; rfl

theorem norm_withLp_fst_le {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (y : WithLp 2 (W × W')) :
    ‖y.fst‖ ≤ ‖y‖ := by apply WithLp.norm_fst_le

theorem norm_withLp_snd_le {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (y : WithLp 2 (W × W')) :
    ‖y.snd‖ ≤ ‖y‖ := by apply WithLp.norm_snd_le

end CurrentPairingInequality
end MonopoleEquations
