import MonopoleEquations.GaugeRepresentations.EquivariantPolynomialBasisValues
import MonopoleEquations.RadialAndCylinderGauges.RegularSolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.EquivariantPolynomialSpan
open PlanarFieldEquations

def equationAction (g : GaugeAmbientAlgebra 2 2) : EquationSpace →L[ℝ] EquationSpace := equationSymmetryAction (1, 1, g)

theorem equationAction_fst (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) (a : Fin 3) : (equationAction g w).fst a = InfinitesimalGaugeAlgebra.adjointAction g (w.fst a) := by
  change selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w.fst a = _
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]

theorem equationAction_snd (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) : (equationAction g w).snd = bifundamentalDoubletFirstRep.groupAction g w.snd := by
  change bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction g w.snd) = _
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl

theorem positiveAction_star_eq_groupAction_star (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (star ((1, 1, g) : SpinGaugeMonoid 2 2)) v = bifundamentalDoubletFirstRep.groupAction (star g) v := by
  change bifundamentalDoubletFirstRep.quaternionMul (star 1) (bifundamentalDoubletFirstRep.groupAction (star g) v) = _
  rw [star_one, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl

theorem equationSpace_ext {w w' : EquationSpace} (h1 : ∀ a, w.fst a = w'.fst a) (h2 : w.snd = w'.snd) : w = w' := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (PiLp.ext h1) h2

theorem groupAction_star_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := congrArg (fun L => L v) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_star_mul_self hg)
theorem groupAction_groupAction_star_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction (star g) v) = v := congrArg (fun L => L v) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul_star_self hg)

theorem equationAction_equationAction_star_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (w : EquationSpace) : equationAction g (equationAction (star g) w) = w := by
  refine equationSpace_ext (fun a => ?_) ?_
  · rw [equationAction_fst, equationAction_fst]
    have := congrArg (fun L => L (w.fst a)) (InfinitesimalGaugeAlgebra.adjointAction_mul g (star g))
    rw [Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one] at this
    exact this.symm
  · rw [equationAction_snd, equationAction_snd, groupAction_groupAction_star_of_mem_unitary hg]

theorem conjugate_apply (e : BoundedPolynomialMap) (g : GaugeAmbientAlgebra 2 2) (d : Fin 6) (m : Fin d → MatterSpace) :
    e.conjugate (1, 1, g) d m = equationAction g (e d fun i => bifundamentalDoubletFirstRep.groupAction (star g) (m i)) := by
  simp only [← positiveAction_star_eq_groupAction_star]; rfl

theorem isEquivariant_iff (e : BoundedPolynomialMap) : e.IsEquivariant ↔ ∀ d, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ m,
    e d (fun i => bifundamentalDoubletFirstRep.groupAction g (m i)) = equationAction g (e d m) := by
  constructor
  · intro h d g hg m
    conv_lhs => rw [← h g hg, conjugate_apply]
    simp only [groupAction_star_groupAction_of_mem_unitary hg]
  · intro h g hg
    funext d
    refine ContinuousMultilinearMap.ext fun m => ?_
    rw [conjugate_apply, ← h d g hg]
    simp only [groupAction_groupAction_star_of_mem_unitary hg]

theorem eval_groupAction_of_isEquivariant {e : BoundedPolynomialMap} (he : e.IsEquivariant) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    e.eval (bifundamentalDoubletFirstRep.groupAction g v) = equationAction g (e.eval v) := by
  simp only [BoundedPolynomialMap.eval, map_sum]
  exact Finset.sum_congr rfl fun d _ => (isEquivariant_iff e).1 he d g hg fun _ => v

def equivariantSubmodule : Submodule ℝ BoundedPolynomialMap where
  carrier := {e | e.IsEquivariant}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, isEquivariant_iff] at *
    intro d g hg m
    simp [ha d g hg, hb d g hg]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, isEquivariant_iff]
    intro d g hg m
    simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, isEquivariant_iff] at *
    intro d g hg m
    simp [ha d g hg]

def evalLinearMap (v : MatterSpace) : equivariantSubmodule →ₗ[ℝ] EquationSpace where
  toFun e := e.1.eval v
  map_add' a b := by simp [BoundedPolynomialMap.eval, Finset.sum_add_distrib]
  map_smul' c a := by simp [BoundedPolynomialMap.eval, Finset.smul_sum]

theorem mem_range_evalLinearMap_of_isEquivariantPolynomialValue {d : ℕ} (hd : d < 6) {w : EquationSpace} (h : IsEquivariantPolynomialValue bifundamentalDoubletFirstRep basePointSpinor d equationAction w) : w ∈ LinearMap.range (evalLinearMap basePointSpinor) := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨⟨Pi.single (M := fun d : Fin 6 => ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace)
    (⟨d, hd⟩ : Fin 6) M, (isEquivariant_iff _).2 fun d' g hg m => ?_⟩, ?_⟩
  · by_cases hd' : d' = ⟨d, hd⟩
    · subst hd'
      rw [Pi.single_eq_same]; exact h1 g hg m
    · rw [Pi.single_eq_of_ne hd']; simp
  · change BoundedPolynomialMap.eval (Pi.single (M := fun d : Fin 6 => ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace)
      (⟨d, hd⟩ : Fin 6) M) basePointSpinor = w
    unfold BoundedPolynomialMap.eval
    rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin 6)]
    · rw [Pi.single_eq_same]; exact h2
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]; simp
    · simp

theorem apply_mem_of_forall_basisVector_mem (R : Submodule ℝ EquationSpace) (φ : GaugeAlgebra →L[ℝ] EquationSpace) (h : ∀ α, φ (InfinitesimalGaugeAlgebra.basisVector α) ∈ R) (ξ : GaugeAlgebra) :
    φ ξ ∈ R := by
  rw [InfinitesimalGaugeAlgebra.eq_sum_smul_basisVector ξ, map_sum]
  exact R.sum_mem fun α _ => by rw [map_smul]; exact R.smul_mem _ (h α)

def inclSelfDualComponent (a : Fin 3) : GaugeAlgebra →L[ℝ] EquationSpace :=
  orthogonalSumProd (piLpCLM fun b => if b = a then ContinuousLinearMap.id ℝ GaugeAlgebra else 0) 0

def inclMatterComponent : MatterSpace →L[ℝ] EquationSpace := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ MatterSpace)

theorem inclSelfDualComponent_fst (a b : Fin 3) (ξ : GaugeAlgebra) : (inclSelfDualComponent a ξ).fst b = if b = a then ξ else 0 := by
  change (if b = a then ContinuousLinearMap.id ℝ GaugeAlgebra else 0) ξ = _
  split_ifs <;> rfl
theorem inclSelfDualComponent_snd (a : Fin 3) (ξ : GaugeAlgebra) : (inclSelfDualComponent a ξ).snd = 0 := rfl
theorem inclMatterComponent_fst (v : MatterSpace) : (inclMatterComponent v).fst = 0 := rfl
theorem inclMatterComponent_snd (v : MatterSpace) : (inclMatterComponent v).snd = v := rfl

theorem inclSelfDualComponent_mem_range_evalLinearMap (a : Fin 3) (ξ : GaugeAlgebra) : inclSelfDualComponent a ξ ∈ LinearMap.range (evalLinearMap basePointSpinor) := by
  refine apply_mem_of_forall_basisVector_mem _ _ (fun α => ?_) ξ
  obtain ⟨d, hd, h⟩ := exists_le_four_isEquivariantPolynomialValue_basisVector α
  refine mem_range_evalLinearMap_of_isEquivariantPolynomialValue (by omega) (h.map (inclSelfDualComponent a) fun g _ w => equationSpace_ext (fun b => ?_) ?_)
  · rw [equationAction_fst, inclSelfDualComponent_fst, inclSelfDualComponent_fst]; split_ifs <;> simp
  · rw [equationAction_snd, inclSelfDualComponent_snd, inclSelfDualComponent_snd, map_zero]

theorem inclMatterComponent_mem_range_evalLinearMap (v : MatterSpace) : inclMatterComponent v ∈ LinearMap.range (evalLinearMap basePointSpinor) := by
  obtain ⟨η, rfl⟩ := (QuaternionicRepresentationFacts.firstRepBasePointOrbitMapBijective 1 (Or.inl rfl)).2 v
  have e : bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint 1) η = ∑ m, bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis m) (bifundamentalDoubletFirstRep.infinitesimalAction (η m) basePointSpinor) := by
    simp [QuaternionicRepresentation.quaternionicOrbitMap, basePointSpinor]
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  refine apply_mem_of_forall_basisVector_mem _ (inclMatterComponent ∘L bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis m) ∘L bifundamentalDoubletFirstRep.infinitesimalAction.flip basePointSpinor) (fun α => ?_) (η m)
  obtain ⟨d, hd, h⟩ := exists_le_four_isEquivariantPolynomialValue_basisVector α
  refine mem_range_evalLinearMap_of_isEquivariantPolynomialValue (d := d + 1) (by omega)
    (((h.infinitesimalAction QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).quaternionMul QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary (quaternionBasis m)).map inclMatterComponent fun g _ w => equationSpace_ext (fun b => ?_) ?_)
  · rw [equationAction_fst, inclMatterComponent_fst, inclMatterComponent_fst]; simp
  · rw [equationAction_snd, inclMatterComponent_snd, inclMatterComponent_snd]

theorem range_evalLinearMap_basePointSpinor_eq_top : LinearMap.range (evalLinearMap basePointSpinor) = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  have e : w = inclSelfDualComponent 0 (w.fst 0) + inclSelfDualComponent 1 (w.fst 1) + inclSelfDualComponent 2 (w.fst 2) + inclMatterComponent w.snd := by
    refine equationSpace_ext (fun a => ?_) ?_
    · simp only [WithLp.add_fst, PiLp.add_apply, inclSelfDualComponent_fst, inclMatterComponent_fst]
      fin_cases a <;> simp
    · simp only [WithLp.add_snd, inclSelfDualComponent_snd, inclMatterComponent_snd, zero_add]
  rw [e]
  exact add_mem (add_mem (add_mem (inclSelfDualComponent_mem_range_evalLinearMap _ _) (inclSelfDualComponent_mem_range_evalLinearMap _ _)) (inclSelfDualComponent_mem_range_evalLinearMap _ _)) (inclMatterComponent_mem_range_evalLinearMap _)

theorem continuous_eval (e : BoundedPolynomialMap) : Continuous e.eval :=
  continuous_finsetSum _ fun d _ => (e d).cont.comp (continuous_pi fun _ => continuous_id)

theorem exists_forall_surjective_of_apply_eq_self {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l : X → E →ₗ[ℝ] E) (hl : ∀ w, Continuous fun x => l x w) (x₀ : X)
    (h : ∀ w, l x₀ w = w) : ∃ δ > 0, ∀ u, ‖u - x₀‖ < δ → ∀ w, ∃ y, l u y = w := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : X → E →L[ℝ] E := fun v => LinearMap.toContinuousLinearMap (l v)
  have hL : Continuous L := continuous_clm_apply.2 hl
  have h0 : L x₀ = 1 := ContinuousLinearMap.ext h
  have ho : IsOpen (L ⁻¹' {x | IsUnit x}) := Units.isOpen.preimage hL
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho x₀ (by
    change IsUnit (L x₀); rw [h0]; exact isUnit_one)
  refine ⟨δ, hδ, fun u hu w => ?_⟩
  obtain ⟨U, hU⟩ : IsUnit (L u) := hb (mem_ball_iff_norm.2 hu)
  refine ⟨U.inv w, ?_⟩
  change L u (U.inv w) = w
  rw [← hU]
  exact congrArg (fun f => f w) U.val_inv

theorem evalLinearMap_apply (v : MatterSpace) (e : equivariantSubmodule) : evalLinearMap v e = e.1.eval v := rfl

theorem exists_isEquivariant_eval_eq_near_basePointSpinor : ∃ δ > 0, ∀ u, ‖u - basePointSpinor‖ < δ → ∀ w : EquationSpace, ∃ e : BoundedPolynomialMap, e.IsEquivariant ∧ e.eval u = w := by
  obtain ⟨T, hT⟩ := LinearMap.exists_rightInverse_of_surjective _ range_evalLinearMap_basePointSpinor_eq_top
  obtain ⟨δ, hδ, h⟩ := exists_forall_surjective_of_apply_eq_self (fun v => evalLinearMap v ∘ₗ T)
    (fun w => by simp only [LinearMap.comp_apply, evalLinearMap_apply]; exact continuous_eval (T w).1) basePointSpinor
    (fun w => by rw [hT]; rfl)
  refine ⟨δ, hδ, fun u hu w => ?_⟩
  obtain ⟨y, hy⟩ := h u hu w
  rw [LinearMap.comp_apply, evalLinearMap_apply] at hy
  exact ⟨(T y).1, (T y).2, hy⟩
end MonopoleEquations.EquivariantPolynomialSpan

namespace MonopoleEquations
open PlanarFieldEquations EquivariantPolynomialSpan

theorem equivariantPolynomialsSpan : EquivariantPolynomialsSpan := by
  obtain ⟨δ, hδ, h⟩ := exists_isEquivariant_eval_eq_near_basePointSpinor
  refine ⟨δ, hδ, fun v ⟨g, hg, hv⟩ w => ?_⟩
  have hu : ‖bifundamentalDoubletFirstRep.groupAction (star g) v - basePointSpinor‖ < δ := by
    rwa [← QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction hg, map_sub, groupAction_groupAction_star_of_mem_unitary hg]
  obtain ⟨e, he, hw⟩ := h _ hu (equationAction (star g) w)
  refine ⟨e, he, ?_⟩
  rw [← groupAction_groupAction_star_of_mem_unitary hg v, eval_groupAction_of_isEquivariant he hg, hw, equationAction_equationAction_star_of_mem_unitary hg]

instance instFactEquivariantPolynomialsSpan : Fact EquivariantPolynomialsSpan := ⟨equivariantPolynomialsSpan⟩
end MonopoleEquations
