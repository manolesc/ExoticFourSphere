import MonopoleEquations.BubbleTreeModels.TreeIsomorphismGauge
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

abbrev VertexData {N q : ℕ} (Dt : TreeChartData B N q) := Σ κ : VertexKind Dt, StandardInnerSpace κ.dim × (RealFourSpace → GaugeAmbientAlgebra r s) × (RealFourSpace → GaugeAmbientAlgebra r s) × ℍ

def IsAdmissibleVertexData {N q k : ℕ} {Dt : TreeChartData B N q} (T' : BubbleTree B N k) (v : Fin T'.numVertices) (Xv : GaugeAmbientAlgebra r s) (d : VertexData Dt) : Prop :=
  ‖d.2.2.2.2‖ = 1 ∧ (T'.numVertices ≠ 1 → d.2.2.2.2 = 1) ∧ d.2.1 ∈ d.1.domain ∧
  (turnFramingThenRotate (T'.bubble v) (Xv * T'.gaugeIdentification v) d.2.2.2.2).BasedIsomorphism (d.1.connection d.2.1) d.2.2.1 d.2.2.2.1 ∧ (d.1.connection d.2.1).IsSmoothAntiSelfDual ∧
  ((T'.bubble v).energy = 0 ↔ d.1 = none) ∧ (d.1 = none → (T'.bubble v).codiffSelfDualKernelDim = 0) ∧
  (d.1 ≠ none → (T'.bubble v).codiffSelfDualKernelDim = d.1.dim + 5 + d.1.rotationIndicator) ∧ (d.1.rotationIndicator = 1 → T'.numVertices = 1) ∧
  (T'.numVertices = 1 → d.1 ≠ none → d.1.rotationIndicator = 1)

section
variable [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] [Fact ZeroEnergyConnectionTrivial] [Fact CentredConnectionChartsExist] [FiniteDimensional ℝ V]
  [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {Dt : TreeChartData B p.numWords p.extension.numConstraints}

theorem exists_isAdmissibleVertexData_of_energy_eq_zero (hP : P.IsQuaternionicUnitary) {k : ℕ} (T' : BubbleTree B p.numWords k) (v : Fin T'.numVertices) (Xv : GaugeAmbientAlgebra r s)
    (hc : Xv * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)) (hvx : (T'.bubble v).IsSmoothAntiSelfDual) (hm : (T'.bubble v).energy = 0) :
    ∃ d : VertexData Dt, IsAdmissibleVertexData T' v Xv d := by
  obtain ⟨o1, m1, -, -, -, -, -, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) hvx _ hc 1 norm_one
  obtain ⟨⟨h0, h1, hIso⟩, -, -⟩ := (Fact.out : ZeroEnergyConnectionTrivial) r s V P (fun _ => 0) hP _ o1 (m1.trans hm)
  obtain ⟨-, -, hK⟩ := (Fact.out : ZeroEnergyConnectionTrivial) r s V P (fun _ => 0) hP _ hvx hm
  refine ⟨⟨none, 0, h0, h1, 1⟩, norm_one, fun _ => rfl, mem_univ _, hIso, flatBubble_isSmoothAntiSelfDual,
    ⟨fun _ => rfl, fun _ => hm⟩, fun _ => ?_, fun h => absurd rfl h, fun h => absurd h (by simp [VertexKind.rotationIndicator]),
    fun _ h => absurd rfl h⟩
  rw [TwoChartConnection.codiffSelfDualKernelDim, hK, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]

theorem exists_unit_rotation_regular_of_energy_pos (hP : P.IsQuaternionicUnitary) (w : TwoChartConnection r s) (hw : w.IsSmoothAntiSelfDual) (hpos : 0 < w.energy) :
    ∃ hr : ℍ, ‖hr‖ = 1 ∧ ∃ (ρ qq : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), 0 < ρ ∧ (w.rotateAndReframe hr 1).HasAxisFieldComponent ρ qq a α ∧
      (w.rotateAndReframe hr 1).IsRotationRegularAt ρ a α := by
  obtain ⟨-, -, -, -, -, -, -, -, hRot⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP _ hw
  obtain ⟨hr, ρ, qq, a, α, hhr, hρ, hq1, bb, hb⟩ := hRot hpos
  obtain ⟨-, -, -, -, -, -, f2, -⟩ := (Fact.out : RotateAndReframeInvariance) r s w hr 1 hw hhr (one_mem _)
  have hs0 : (EuclideanSpace.single 0 (ρ : ℝ) : RealFourSpace) ≠ 0 := by
    intro h
    have := congrArg (fun w : RealFourSpace => w 0) h
    simp only [EuclideanSpace.single_apply, if_true, PiLp.zero_apply] at this
    exact hρ.ne' (by exact_mod_cast this)
  refine ⟨hr, hhr, ρ, qq, a, α, hρ, ?_, isRotationRegularAt_of_rotated_deriv_ne_zero _ _ hr ρ a α hs0 f2 bb hb⟩
  unfold TwoChartConnection.HasAxisFieldComponent; rw [f2 _ hs0]; exact hq1

set_option maxHeartbeats 1000000 in
theorem exists_isAdmissibleVertexData_of_numVertices_eq_one (hG : IsRegularCoverData 𝒟 p b ε Dt) (hP : P.IsQuaternionicUnitary) {k : ℕ} (T' : BubbleTree B p.numWords k) (v : Fin T'.numVertices)
    (Xv : GaugeAmbientAlgebra r s) (hc : Xv * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)) (hvx : (T'.bubble v).IsSmoothAntiSelfDual) (hpos : 0 < (T'.bubble v).energy)
    (hcen : (T'.bubble v).IsCentred) (hn : T'.numVertices = 1) : ∃ d : VertexData Dt, IsAdmissibleVertexData T' v Xv d := by
  obtain ⟨o1, -, m1, -, -, -, -, -⟩ := (Fact.out : RotateAndReframeInvariance) r s (T'.bubble v) 1 _ hvx norm_one hc
  obtain ⟨hr, hhr, ρ, qq, a, α, hρ, hrot, hreg⟩ := exists_unit_rotation_regular_of_energy_pos hP _ o1 (by rw [m1]; exact hpos)
  obtain ⟨o2, m2, c2, d2, -, -, -, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) hvx _ hc hr hhr
  obtain ⟨-, hC6⟩ := (Fact.out : CentredConnectionChartsExist) r s V P (fun _ => 0) hP _ o2 (by rw [m2]; exact hpos) (c2 hcen)
  obtain ⟨d', hd', -⟩ := hC6 ρ qq a α hρ hrot hreg
  have hK : (turnFramingThenRotate (T'.bubble v) (Xv * T'.gaugeIdentification v) hr).codiffSelfDualKernelDim = ((T'.bubble v).codiffSelfDualKernelDim - 6) + 6 := by omega
  obtain ⟨i, x, hx, h0, h1, hI⟩ := (hG.vertex_covers _ _ o2 (by rw [m2]; exact hpos) (c2 hcen)).2 hK
    ⟨ρ, qq, a, α, hρ, hrot, hreg⟩
  refine ⟨⟨some ⟨(T'.bubble v).codiffSelfDualKernelDim - 6, true, i⟩, x, h0, h1, hr⟩, hhr, fun h => absurd hn h, hx, hI,
    ((hG.vertex_admissible_of_mem _ _ i).1 x hx).1, ⟨fun h => absurd h hpos.ne', fun h => (by cases h)⟩, fun h => (by cases h),
    fun _ => ?_, fun _ => hn, fun _ _ => by simp [VertexKind.rotationIndicator]⟩
  simp only [VertexKind.dim, VertexKind.rotationIndicator, if_true]
  omega

set_option maxHeartbeats 1000000 in
theorem exists_isAdmissibleVertexData_of_numVertices_ne_one (hG : IsRegularCoverData 𝒟 p b ε Dt) (hP : P.IsQuaternionicUnitary) {k : ℕ} (T' : BubbleTree B p.numWords k) (v : Fin T'.numVertices)
    (Xv : GaugeAmbientAlgebra r s) (hc : Xv * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)) (hvx : (T'.bubble v).IsSmoothAntiSelfDual) (hpos : 0 < (T'.bubble v).energy)
    (hcen : (T'.bubble v).IsCentred) (hn : T'.numVertices ≠ 1) : ∃ d : VertexData Dt, IsAdmissibleVertexData T' v Xv d := by
  obtain ⟨o2, m2, c2, d2, -, -, -, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) hvx _ hc 1 norm_one
  obtain ⟨⟨d', hd', -⟩, -⟩ := (Fact.out : CentredConnectionChartsExist) r s V P (fun _ => 0) hP _ o2 (by rw [m2]; exact hpos)
    (c2 hcen)
  have hK : (turnFramingThenRotate (T'.bubble v) (Xv * T'.gaugeIdentification v) 1).codiffSelfDualKernelDim = ((T'.bubble v).codiffSelfDualKernelDim - 5) + 5 := by omega
  obtain ⟨i, x, hx, h0, h1, hI⟩ := (hG.vertex_covers _ _ o2 (by rw [m2]; exact hpos) (c2 hcen)).1 hK
  refine ⟨⟨some ⟨(T'.bubble v).codiffSelfDualKernelDim - 5, false, i⟩, x, h0, h1, 1⟩, norm_one, fun _ => rfl, hx, hI,
    ((hG.vertex_admissible_of_mem _ _ i).1 x hx).1, ⟨fun h => absurd h hpos.ne', fun h => (by cases h)⟩, fun h => (by cases h),
    fun _ => ?_, fun h => absurd h (by simp [VertexKind.rotationIndicator]), fun h => absurd h hn⟩
  simp only [VertexKind.dim, VertexKind.rotationIndicator, Bool.false_eq_true, if_false]
  omega

theorem exists_isAdmissibleVertexData (hG : IsRegularCoverData 𝒟 p b ε Dt) (hP : P.IsQuaternionicUnitary) {k : ℕ} (T' : BubbleTree B p.numWords k) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hT : T'.IsAdmissible 𝒟 ε₀) (hN : T'.IsNormalized) (v : Fin T'.numVertices) (Xv : GaugeAmbientAlgebra r s)
    (hX : Xv ∈ unitary (GaugeAmbientAlgebra r s)) : ∃ d : VertexData Dt, IsAdmissibleVertexData T' v Xv d := by
  have hc : Xv * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s) := Submonoid.mul_mem _ hX (hT.norm_spinFrame_eq_one_and_unitary v).2.2
  have hvx := hT.bubble_isInstanton v
  by_cases hm : (T'.bubble v).energy = 0
  · exact exists_isAdmissibleVertexData_of_energy_eq_zero hP T' v Xv hc hvx hm
  · have hpos : 0 < (T'.bubble v).energy := by
      rcases hT.le_energy_or_flat_with_two_children v with h | ⟨h, -⟩
      · linarith
      · exact absurd (by simp [TwoChartConnection.energy, h]) hm
    have hcen : (T'.bubble v).IsCentred := hN.centered_and_scaled_of_energy_pos v hpos
    by_cases hn : T'.numVertices = 1
    · exact exists_isAdmissibleVertexData_of_numVertices_eq_one hG hP T' v Xv hc hvx hpos hcen hn
    · exact exists_isAdmissibleVertexData_of_numVertices_ne_one hG hP T' v Xv hc hvx hpos hcen hn
end

theorem exists_forall_isAdmissibleVertexData {N q k : ℕ} {Dt : TreeChartData B N q} (T' : BubbleTree B N k) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hstep : ∀ v (Xv : GaugeAmbientAlgebra r s), Xv ∈ unitary (GaugeAmbientAlgebra r s) → ∃ d : VertexData Dt, IsAdmissibleVertexData T' v Xv d)
    (hroot : ∀ v, T'.parent v = none → h (T'.chartIndex v) (T'.attachingPoint v) ∈ unitary (GaugeAmbientAlgebra r s))
    (hlt : ∀ v q, T'.parent v = some q → q < v) :
    ∃ U : Fin T'.numVertices → VertexData Dt, ∀ v, IsAdmissibleVertexData T' v (gaugeAtAttachingPoint T' h (fun q => (U q).2.2.1) v) (U v) := by
  have key : ∀ m, m ≤ T'.numVertices → ∃ U : Fin T'.numVertices → VertexData Dt, ∀ v : Fin T'.numVertices, v.val < m →
      IsAdmissibleVertexData T' v (gaugeAtAttachingPoint T' h (fun q => (U q).2.2.1) v) (U v) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => ⟨none, 0, fun _ => 1, fun _ => 1, 1⟩, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨U, hU⟩ := ih (by omega)
      let v₀ : Fin T'.numVertices := ⟨m, by omega⟩
      have hXu : gaugeAtAttachingPoint T' h (fun q => (U q).2.2.1) v₀ ∈ unitary (GaugeAmbientAlgebra r s) := by
        unfold gaugeAtAttachingPoint
        cases hp : T'.parent v₀ with
        | none => simpa using hroot v₀ hp
        | some q' =>
          have := hU q' (hlt v₀ q' hp)
          simp only [Option.map_some, Option.getD_some]
          exact (this.2.2.2.1.isSmoothUnitaryOn_chartZero).mem_unitary _ (mem_univ _)
      obtain ⟨d0, hd0⟩ := hstep v₀ _ hXu
      refine ⟨Function.update U v₀ d0, fun v hv => ?_⟩
      have hXeq : gaugeAtAttachingPoint T' h (fun q => (Function.update U v₀ d0 q).2.2.1) v =
          gaugeAtAttachingPoint T' h (fun q => (U q).2.2.1) v := by
        unfold gaugeAtAttachingPoint
        cases hp : T'.parent v with
        | none => rfl
        | some q' =>
          have hl := hlt v q' hp
          have hne : q' ≠ v₀ := by
            intro e
            have : q'.val < v.val := hl
            rw [e] at this
            simp [v₀] at this
            omega
          simp only [Option.map_some, Option.getD_some]
          rw [Function.update_of_ne hne]
      rw [hXeq]
      by_cases hvv : v = v₀
      · subst hvv; simpa using hd0
      · rw [Function.update_of_ne hvv]
        exact hU v (by have : v.val ≠ m := fun e => hvv (Fin.ext e); omega)
  obtain ⟨U, hU⟩ := key T'.numVertices le_rfl
  exact ⟨U, fun v => hU v v.2⟩

end BubbleTreeCover
end MonopoleEquations
