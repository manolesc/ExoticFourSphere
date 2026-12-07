import MonopoleEquations.ThinTubeGluing.FieldGaugeTransformKernelComposition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval

theorem screwMotionLift_mem_unitary [Fact FrameChangeActionProperties] : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have A := (Fact.out : FrameChangeActionProperties)
  have h1 : torusExp baseType Real.pi ∈ unitary (GaugeAmbientAlgebra 2 2) := A.2.2.2.2.2.2.2.2.2.1 baseType Real.pi
  have h2 : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := A.2.2.2.2.2.2.2.2.1
  simp only [screwMotionLift, typeIsotropy]
  exact Submonoid.mul_mem _ h1 (Unitary.star_mem h2)

theorem positiveAction_rotationLift_apply (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α / 2)) (bifundamentalDoubletFirstRep.groupAction h v) := rfl

theorem norm_positiveAction_rotationLift {α : ℝ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) v‖ = ‖v‖ := by
  rw [positiveAction_rotationLift_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_quaternionExpJ, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hh]

theorem infinitesimalAction_groupAction {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction h v) = bifundamentalDoubletFirstRep.groupAction h (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ) v) := by
  have e := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hh (InfinitesimalGaugeAlgebra.adjointAction (star h) ξ))
  simp only [ContinuousLinearMap.mul_apply] at e
  rw [e, ← ContinuousLinearMap.mul_apply (InfinitesimalGaugeAlgebra.adjointAction h), ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hh, InfinitesimalGaugeAlgebra.adjointAction_one]
  rfl

theorem positiveAction_rotationLift_mem_seedSlice {α : ℝ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {y : Fin 4 → ℝ} {x x' : RealFourSpace}
    (hs : rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (rotatingSeedOfType y x')) {φ : MatterSpace} (hφ : φ ∈ seedSlice y x') :
    bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) φ ∈ seedSlice y x := by
  intro ξ
  rw [hs, positiveAction_rotationLift_apply, positiveAction_rotationLift_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_quaternionMul, norm_quaternionExpJ, infinitesimalAction_groupAction hh,
    bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hh]
  simp only [one_pow, one_mul]
  exact hφ _

theorem seedSlice_eq_of_rotatingSeed_eq {y : Fin 4 → ℝ} {x x' : RealFourSpace} (hs : rotatingSeedOfType y x = rotatingSeedOfType y x') : seedSlice y x = seedSlice y x' := by
  simp only [seedSlice, hs]

theorem unitarizer_positiveAction_eq_adjointAction [Fact NormalizedOneAddIsGaugeChart] {α : ℝ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {y : Fin 4 → ℝ} {δ₁ K : ℝ}
    (hK : 0 < K) {Ze : RealFourSpace × MatterSpace → GaugeAlgebra}
    (hZ : ∀ x w, planeComplexCoord x ≠ 0 → ‖w‖ < δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x‖ ≤ K * ‖w‖ ∧ ‖Ze (x, w)‖ ≤ K * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ ≤ K * δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x → η = Ze (x, w))
    {x x' : RealFourSpace} (hx : planeComplexCoord x ≠ 0) (hx' : planeComplexCoord x' ≠ 0) (hs : rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (rotatingSeedOfType y x'))
    {w' : MatterSpace} (hw' : ‖w'‖ < δ₁) :
    Ze (x, bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) w') = InfinitesimalGaugeAlgebra.adjointAction h (Ze (x', w')) := by
  obtain ⟨h1, -, h3, -⟩ := hZ x' w' hx' hw'
  have hw : ‖bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) w'‖ < δ₁ := by rw [norm_positiveAction_rotationLift hh]; exact hw'
  refine ((hZ x _ hx hw).2.2.2 _ ?_ ?_).symm
  · rw [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hh]; exact h3.trans (mul_le_mul_of_nonneg_left hw'.le hK.le)
  · have e : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (InfinitesimalGaugeAlgebra.adjointAction h (Ze (x', w')))) (rotatingSeedOfType y x + bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) w') - rotatingSeedOfType y x =
        bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x', w'))) (rotatingSeedOfType y x' + w') - rotatingSeedOfType y x') := by
      rw [(Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.2 h hh _, hs, ← map_add, map_sub]
      congr 1
      rw [positiveAction_rotationLift_apply, positiveAction_rotationLift_apply, groupAction_quaternionMul_comm, ← groupAction_mul_apply, ← groupAction_mul_apply, mul_assoc, mul_assoc,
        Unitary.star_mul_self_of_mem hh, mul_one]
    rw [e]
    exact positiveAction_rotationLift_mem_seedSlice hh hs h1

theorem unitarizer_eq_of_rotatingSeed_eq {y : Fin 4 → ℝ} {δ₁ K : ℝ} (hK : 0 < K) {Ze : RealFourSpace × MatterSpace → GaugeAlgebra}
    (hZ : ∀ x w, planeComplexCoord x ≠ 0 → ‖w‖ < δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x‖ ≤ K * ‖w‖ ∧ ‖Ze (x, w)‖ ≤ K * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ ≤ K * δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x → η = Ze (x, w))
    {x x' : RealFourSpace} (hx : planeComplexCoord x ≠ 0) (hx' : planeComplexCoord x' ≠ 0) (hs : rotatingSeedOfType y x = rotatingSeedOfType y x') {w : MatterSpace} (hw : ‖w‖ < δ₁) :
    Ze (x, w) = Ze (x', w) := by
  obtain ⟨h1, -, h3, -⟩ := hZ x' w hx' hw
  refine ((hZ x w hx hw).2.2.2 _ (h3.trans (mul_le_mul_of_nonneg_left hw.le hK.le)) ?_).symm
  rw [hs, seedSlice_eq_of_rotatingSeed_eq hs]; exact h1

section
variable [Fact CoverCoordinateDeckProperties]

theorem unitary_conj_eq_of_mem_ineffectiveKernel {g γ : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγ : γ ∈ ineffectiveKernel) : star g * γ * g = γ := by
  rw [mul_assoc, mul_comm_of_mem_ineffectiveKernel hγ g, ← mul_assoc, Unitary.star_mul_self_of_mem hg, one_mul]

theorem defect_mul_left_mem_ineffectiveKernel {a b m m' Z W : GaugeAmbientAlgebra 2 2} (ha : a ∈ ineffectiveKernel) (hb : b ∈ ineffectiveKernel)
    (h : star m * Z * m' * W ∈ ineffectiveKernel) : star (a * m) * Z * (b * m') * W ∈ ineffectiveKernel := by
  have e : star (a * m) * Z * (b * m') * W = (star m * Z * m' * W) * (b * star a) := by
    rw [star_mul, mul_comm_of_mem_ineffectiveKernel hb m']
    simp only [mul_assoc]
    rw [mul_comm_of_mem_ineffectiveKernel hb W, mul_comm_of_mem_ineffectiveKernel (star_mem_ineffectiveKernel ha) (Z * (m' * (W * b)))]
    simp only [mul_assoc]
  rw [e]; exact mul_mem_ineffectiveKernel h (mul_mem_ineffectiveKernel hb (star_mem_ineffectiveKernel ha))

theorem normalizedOneAdd_defect_mem_ineffectiveKernel_of_rotation [Fact NormalizedOneAddIsGaugeChart] {G : RealFourSpace → GaugeAmbientAlgebra 2 2} {γ h h' : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) {x x' : RealFourSpace} (hG : G x * h' = γ * h * G x') (hGu : G x ∈ unitary (GaugeAmbientAlgebra 2 2))
    {a b : GaugeAlgebra} (hab : a = InfinitesimalGaugeAlgebra.adjointAction h b) : star (normalizedOneAdd a * G x) * h * (normalizedOneAdd b * G x') * star h' ∈ ineffectiveKernel := by
  have hNb := normalizedOneAdd_mem_unitary b
  have e1 : h * G x' = star γ * (G x * h') := by
    rw [hG, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem (mem_unitary_of_mem_ineffectiveKernel hγ), one_mul]
  have e : star (normalizedOneAdd a * G x) * h * (normalizedOneAdd b * G x') * star h' = star γ := by
    rw [hab, (Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.2 h hh b]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star h) h, Unitary.star_mul_self_of_mem hh, one_mul, ← mul_assoc (star (normalizedOneAdd b)) (normalizedOneAdd b),
      Unitary.star_mul_self_of_mem hNb, one_mul, ← mul_assoc h (G x'), e1]
    simp only [mul_assoc]
    rw [Unitary.mul_star_self_of_mem hh', mul_one, ← mul_assoc, unitary_conj_eq_of_mem_ineffectiveKernel hGu (star_mem_ineffectiveKernel hγ)]
  rw [e]; exact star_mem_ineffectiveKernel hγ

theorem normalizedOneAdd_defect_mem_ineffectiveKernel_of_eq [Fact NormalizedOneAddIsGaugeChart] {G : RealFourSpace → GaugeAmbientAlgebra 2 2} {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) {x x' : RealFourSpace} (hG : G x = γ * G x')
    (hGu : G x ∈ unitary (GaugeAmbientAlgebra 2 2)) (a : GaugeAlgebra) : star (normalizedOneAdd a * G x) * (normalizedOneAdd a * G x') ∈ ineffectiveKernel := by
  have hNa := normalizedOneAdd_mem_unitary a
  have e1 : G x' = star γ * G x := by
    rw [hG, ← mul_assoc, Unitary.star_mul_self_of_mem (mem_unitary_of_mem_ineffectiveKernel hγ), one_mul]
  have e : star (normalizedOneAdd a * G x) * (normalizedOneAdd a * G x') = star γ := by
    simp only [star_mul, mul_assoc]
    rw [← mul_assoc (star (normalizedOneAdd a)) (normalizedOneAdd a), Unitary.star_mul_self_of_mem hNa, one_mul, e1, ← mul_assoc,
      unitary_conj_eq_of_mem_ineffectiveKernel hGu (star_mem_ineffectiveKernel hγ)]
  rw [e]; exact star_mem_ineffectiveKernel hγ

theorem isUnitaryGauge_rotatingSeed {y : Fin 4 → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (huni : ∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ) (x : RealFourSpace) :
    IsUnitaryGaugeOfType y δ₁ x (rotatingSeedOfType y x) := by
  rw [huni]; refine ⟨fun ξ => ?_, by simpa using hδ₁⟩
  rw [sub_self, inner_zero_right]

theorem unitaryGaugeDefect_mem_ineffectiveKernel_of_rotation {y : Fin 4 → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (huni : ∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ)
    (hgam : ∀ x v g, g ∈ unitary (GaugeAmbientAlgebra 2 2) → IsUnitaryGaugeOfType y δ₁ x v → IsUnitaryGaugeOfType y δ₁ x (bifundamentalDoubletFirstRep.groupAction g v) → g ∈ ineffectiveKernel)
    {x x' : RealFourSpace} {m m' h h' : GaugeAmbientAlgebra 2 2} {α : ℝ} (hmu : m ∈ unitary (GaugeAmbientAlgebra 2 2)) (hm'u : m' ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) {a0 a1 : MatterSpace}
    (hm : bifundamentalDoubletFirstRep.groupAction m a0 = rotatingSeedOfType y x) (hm' : bifundamentalDoubletFirstRep.groupAction m' a1 = rotatingSeedOfType y x') (hP : a0 = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h') a1)
    (hs : rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (rotatingSeedOfType y x')) : star m * h * m' * star h' ∈ ineffectiveKernel := by
  have hgu : h * m' * star h' * star m ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hh hm'u) (Unitary.star_mem hh'))
      (Unitary.star_mem hmu)
  have hact : bifundamentalDoubletFirstRep.groupAction (h * m' * star h' * star m) (rotatingSeedOfType y x) = rotatingSeedOfType y x := by
    have e0 : bifundamentalDoubletFirstRep.groupAction (star m) (rotatingSeedOfType y x) = a0 := by rw [← hm, groupAction_star_groupAction hmu]
    rw [groupAction_mul_apply, e0, hP, groupAction_mul_apply, positiveAction_rotationLift_apply, groupAction_quaternionMul_comm, groupAction_star_groupAction hh', groupAction_mul_apply, groupAction_quaternionMul_comm,
      hm', groupAction_quaternionMul_comm, hs, positiveAction_rotationLift_apply]
  have hg : h * m' * star h' * star m ∈ ineffectiveKernel :=
    hgam x _ _ hgu (isUnitaryGauge_rotatingSeed hδ₁ huni x) (by rw [hact]; exact isUnitaryGauge_rotatingSeed hδ₁ huni x)
  have e : star m * h * m' * star h' = star m * (h * m' * star h' * star m) * m := by
    simp only [mul_assoc]; rw [Unitary.star_mul_self_of_mem hmu, mul_one]
  rw [e, unitary_conj_eq_of_mem_ineffectiveKernel hmu hg]; exact hg

theorem unitaryGaugeDefect_mem_ineffectiveKernel_of_eq {y : Fin 4 → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (huni : ∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ)
    (hgam : ∀ x v g, g ∈ unitary (GaugeAmbientAlgebra 2 2) → IsUnitaryGaugeOfType y δ₁ x v → IsUnitaryGaugeOfType y δ₁ x (bifundamentalDoubletFirstRep.groupAction g v) → g ∈ ineffectiveKernel)
    {x x' : RealFourSpace} {m m' : GaugeAmbientAlgebra 2 2} (hmu : m ∈ unitary (GaugeAmbientAlgebra 2 2)) (hm'u : m' ∈ unitary (GaugeAmbientAlgebra 2 2)) {a0 : MatterSpace}
    (hm : bifundamentalDoubletFirstRep.groupAction m a0 = rotatingSeedOfType y x) (hm' : bifundamentalDoubletFirstRep.groupAction m' a0 = rotatingSeedOfType y x') (hs : rotatingSeedOfType y x = rotatingSeedOfType y x') :
    star m * m' ∈ ineffectiveKernel := by
  have hgu : m' * star m ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ hm'u (Unitary.star_mem hmu)
  have hact : bifundamentalDoubletFirstRep.groupAction (m' * star m) (rotatingSeedOfType y x) = rotatingSeedOfType y x := by
    have e0 : bifundamentalDoubletFirstRep.groupAction (star m) (rotatingSeedOfType y x) = a0 := by rw [← hm, groupAction_star_groupAction hmu]
    rw [groupAction_mul_apply, e0, hm', hs]
  have hg : m' * star m ∈ ineffectiveKernel :=
    hgam x _ _ hgu (isUnitaryGauge_rotatingSeed hδ₁ huni x) (by rw [hact]; exact isUnitaryGauge_rotatingSeed hδ₁ huni x)
  have e : star m * m' = star m * (m' * star m) * m := by
    simp only [mul_assoc]; rw [Unitary.star_mul_self_of_mem hmu, mul_one]
  rw [e, unitary_conj_eq_of_mem_ineffectiveKernel hmu hg]; exact hg

theorem snd_fieldSymmetryAction (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem groupAction_snd_eq_positiveAction_rotationLift {G : RealFourSpace → GaugeAmbientAlgebra 2 2} {P : RealFourSpace → FieldSpace} {γ h h' : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) {x x' : RealFourSpace} {α : ℝ}
    (hG : G x * h' = γ * h * G x') (hP : P x = fieldSymmetryAction (rotationLift α h') (P x')) :
    bifundamentalDoubletFirstRep.groupAction (G x) (P x).snd = bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) (bifundamentalDoubletFirstRep.groupAction (G x') (P x').snd) := by
  rw [hP, snd_fieldSymmetryAction, positiveAction_rotationLift_apply, groupAction_quaternionMul_comm, ← groupAction_mul_apply, hG, groupAction_mul_apply, groupAction_mul_apply, groupAction_eq_self_of_mem_ineffectiveKernel hγ, positiveAction_rotationLift_apply]

theorem groupAction_snd_eq_of_mem_ineffectiveKernel {G : RealFourSpace → GaugeAmbientAlgebra 2 2} {P : RealFourSpace → FieldSpace} {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) {x x' : RealFourSpace}
    (hG : G x = γ * G x') (hP : P x = P x') :
    bifundamentalDoubletFirstRep.groupAction (G x) (P x).snd = bifundamentalDoubletFirstRep.groupAction (G x') (P x').snd := by
  rw [hP, hG, groupAction_mul_apply, groupAction_eq_self_of_mem_ineffectiveKernel hγ]

end

end UnitarizingGaugeMap
end MonopoleEquations
