import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.EquivariantPolynomialSpan
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

def IsEquivariantPolynomialValue (P : QuaternionicRepresentation r s V) (v₀ : V) (d : ℕ) (A : GaugeAmbientAlgebra r s → W →L[ℝ] W) (c : W) : Prop :=
  ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) W,
    (∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ m, M (fun i => P.groupAction g (m i)) = A g (M m)) ∧ M (fun _ => v₀) = c

variable {P : QuaternionicRepresentation r s V} {v₀ : V} {d : ℕ} {A : GaugeAmbientAlgebra r s → W →L[ℝ] W} {A' : GaugeAmbientAlgebra r s → W' →L[ℝ] W'} {c : W}

theorem IsEquivariantPolynomialValue.of_invariant (hc : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), A g c = c) : IsEquivariantPolynomialValue P v₀ 0 A c :=
  ⟨ContinuousMultilinearMap.uncurry0 ℝ _ c, fun g hg m => by simp [hc g hg], by simp⟩

theorem IsEquivariantPolynomialValue.map (h : IsEquivariantPolynomialValue P v₀ d A c) (L : W →L[ℝ] W')
    (hL : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ w, L (A g w) = A' g (L w)) : IsEquivariantPolynomialValue P v₀ d A' (L c) := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨L.compContinuousMultilinearMap M, fun g hg m => ?_, ?_⟩
  · simp [h1 g hg, hL g hg]
  · simp [h2]

theorem IsEquivariantPolynomialValue.apply_bilinear (h : IsEquivariantPolynomialValue P v₀ d A c) (B : V →L[ℝ] W →L[ℝ] W')
    (hB : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v w, B (P.groupAction g v) (A g w) = A' g (B v w)) :
    IsEquivariantPolynomialValue P v₀ (d + 1) A' (B v₀ c) := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin (d + 1) => V)
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => V) W W').flip M ∘L B),
    fun g hg m => ?_, ?_⟩
  · change B (P.groupAction g (m 0)) (M fun i => P.groupAction g (Fin.tail m i)) = A' g (B (m 0) (M (Fin.tail m)))
    rw [h1 g hg, hB g hg]
  · change B v₀ (M fun _ => v₀) = _
    rw [h2]

theorem IsEquivariantPolynomialValue.smul (h : IsEquivariantPolynomialValue P v₀ d A c) (t : ℝ) : IsEquivariantPolynomialValue P v₀ d A (t • c) :=
  h.map (t • ContinuousLinearMap.id ℝ W) fun g _ w => by simp

theorem adjointAction_basisVector_inr_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (b : Fin s) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = InfinitesimalGaugeAlgebra.basisVector (.inr b) := by
  ext (⟨a, k⟩ | c)
  · simp [InfinitesimalGaugeAlgebra.adjointAction_inl, InfinitesimalGaugeAlgebra.basisVector]
  · simp [InfinitesimalGaugeAlgebra.adjointAction_inr, ((mem_unitary_iff g).1 hg).2 c]

theorem infinitesimalAction_adjointAction_groupAction (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) (v : V) :
    P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (P.groupAction g v) = P.groupAction g (P.infinitesimalAction ξ v) :=
  (congrArg (fun L => L v) (hP.groupAction_mul_infinitesimalAction hg ξ)).symm

theorem IsEquivariantPolynomialValue.basisVector_inr (b : Fin s) : IsEquivariantPolynomialValue P v₀ 0 InfinitesimalGaugeAlgebra.adjointAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) :=
  IsEquivariantPolynomialValue.of_invariant fun _ hg => adjointAction_basisVector_inr_of_mem_unitary hg b

theorem IsEquivariantPolynomialValue.infinitesimalAction (hP : P.IsQuaternionicUnitary) {ξ : InfinitesimalGaugeAlgebra r s} (h : IsEquivariantPolynomialValue P v₀ d InfinitesimalGaugeAlgebra.adjointAction ξ) : IsEquivariantPolynomialValue P v₀ (d + 1) P.groupAction (P.infinitesimalAction ξ v₀) :=
  h.apply_bilinear P.infinitesimalAction.flip fun _ hg v ξ => infinitesimalAction_adjointAction_groupAction hP hg ξ v

theorem IsEquivariantPolynomialValue.infinitesimalAction_basisVector_inr (hP : P.IsQuaternionicUnitary) {w : V} (h : IsEquivariantPolynomialValue P v₀ d P.groupAction w) (b : Fin s) :
    IsEquivariantPolynomialValue P v₀ d P.groupAction (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) w) :=
  h.map (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) fun g hg v => by
    rw [← infinitesimalAction_adjointAction_groupAction hP hg, adjointAction_basisVector_inr_of_mem_unitary hg]

theorem IsEquivariantPolynomialValue.quaternionMul (hP : P.IsQuaternionicUnitary) {w : V} (h : IsEquivariantPolynomialValue P v₀ d P.groupAction w) (a : ℍ) : IsEquivariantPolynomialValue P v₀ d P.groupAction (P.quaternionMul a w) :=
  h.map (P.quaternionMul a) fun g _ v => (congrArg (fun L => L v) (hP.groupAction_commute_quaternionMul g a)).symm

theorem IsEquivariantPolynomialValue.couplingScale_polarizedMomentMap (hP : P.IsQuaternionicUnitary) {w : V} (h : IsEquivariantPolynomialValue P v₀ d P.groupAction w) (k : Fin 3) (t : GaugeFactor r s → ℝ) :
    IsEquivariantPolynomialValue P v₀ (d + 1) InfinitesimalGaugeAlgebra.adjointAction (InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap k v₀ w)) :=
  (h.apply_bilinear (P.polarizedMomentMap k) fun _ hg v w => hP.polarizedMomentMap_groupAction hg k v w).map (InfinitesimalGaugeAlgebra.couplingScale t) fun g _ ξ => InfinitesimalGaugeAlgebra.couplingScale_adjointAction t g ξ
end MonopoleEquations.EquivariantPolynomialSpan
