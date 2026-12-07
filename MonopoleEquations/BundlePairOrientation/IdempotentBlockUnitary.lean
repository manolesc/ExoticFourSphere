import MonopoleEquations.BundlePairOrientation.IdempotentBlockAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace IdempotentBlockMap

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem snd_snd_mem_unitary {g : SpinGaugeMonoid r s} (h : g ∈ unitary (SpinGaugeMonoid r s)) : g.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.2⟩

theorem norm_fst_apply_eq_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (h : g ∈ unitary (GaugeAmbientAlgebra r s)) (j : Fin r) : ‖g.1 j‖ = 1 := by
  rw [← QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm]
  have := congrArg (fun z : GaugeAmbientAlgebra r s => z.1 j) (Unitary.star_mul_self_of_mem h)
  simpa using this

theorem comm_positiveAction_and_negativeAction (P : QuaternionicRepresentation r s V) (c : V →L[ℝ] V) (hq : ∀ a, c * P.quaternionMul a = P.quaternionMul a * c)
    (hact : ∀ g, c * P.groupAction g = P.groupAction g * c) (k : SpinGaugeMonoid r s) :
    c * P.positiveAction k = P.positiveAction k * c ∧ c * P.negativeAction k = P.negativeAction k * c := by
  constructor
  · simp only [QuaternionicRepresentation.positiveAction]; rw [← mul_assoc, hq, mul_assoc, hact, mul_assoc]
  · simp only [QuaternionicRepresentation.negativeAction]; rw [← mul_assoc, hq, mul_assoc, hact, mul_assoc]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isBundleMorphism_mul_add_one_sub {κ : TransitionCocycle 𝒜 V} {G : 𝒜.LocalFamily (V →L[ℝ] V)} (π : V →L[ℝ] V) (hG : κ.IsBundleMorphism κ G)
    (hπ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π * κ a b x = κ a b x * π) :
    κ.IsBundleMorphism κ (fun a x => G a x * π + (1 - π)) :=
  ⟨fun a => ((hG.isSmooth a).mul contDiffOn_const).add contDiffOn_const,
    fun a b x hx => proj_add_compl_mul_comm_of_intertwines π _ _ _ (hπ a b x hx) (hG.comp_transition_eq a b x hx)⟩

theorem isInvertible_groupAction_mul_add_one_sub {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (π : V →L[ℝ] V) (hidem : π * π = π)
    (hact : ∀ g, π * P.groupAction g = P.groupAction g * π) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    (P.groupAction g * π + (1 - π)).IsInvertible := by
  refine isInvertible_of_mul_eq_one _ (P.groupAction (star g) * π + (1 - π)) ?_ ?_
  · rw [mul_proj_add_compl_mul _ _ _ hidem (hact _), hP.groupAction_star_mul_self hg, one_mul_proj_add_compl]
  · rw [mul_proj_add_compl_mul _ _ _ hidem (hact _), hP.groupAction_mul_star_self hg, one_mul_proj_add_compl]

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V]

theorem isIso_groupAction_mul_add_one_sub [Fact BundlePairAxioms] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B)
    (π : V →L[ℝ] V) (hidem : π * π = π) (hq : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π)
    (hact : ∀ g, π * P.groupAction g = P.groupAction g * π) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hg : B.IsGaugeTransformation g) :
    B.spinorPair.IsIso B.spinorPair (fun a x => P.groupAction (g a x) * π + (1 - π)) (fun a x => P.groupAction (g a x) * π + (1 - π)) := by
  have h := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  obtain ⟨hP1, hM1, -⟩ := h.2.2.2.2.2.1 g hg
  have hc := comm_positiveAction_and_negativeAction P π hq hact
  refine h.2.2.2.2.1 _ ⟨isBundleMorphism_mul_add_one_sub π hP1.1 (fun a b x _ => (hc _).1),
    fun a x hx => isInvertible_groupAction_mul_add_one_sub hP π hidem hact (hg.mem_unitary a x hx)⟩
    (isBundleMorphism_mul_add_one_sub π hM1.1 (fun a b x _ => (hc _).2)) ?_
  intro a x _ p
  exact mul_add_one_sub_comm_of_comm π _ _ (hq p).symm (hP.groupAction_commute_quaternionMul _ _).symm

end

theorem adjointAction_single (g : GaugeAmbientAlgebra r s) (j : Fin r) (v : ℍ) (hv : v.re = 0) :
    InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.single j v) = InfinitesimalGaugeAlgebra.single j (g.1 j * v * star (g.1 j)) := by
  have hv' : star v = -v := by ext <;> simp [hv]
  have hs : star ((Pi.single j v, 0) : GaugeAmbientAlgebra r s) = -((Pi.single j v, 0) : GaugeAmbientAlgebra r s) := by
    refine Prod.ext (funext fun i => ?_) (funext fun b => ?_)
    · by_cases h : i = j
      · subst h; simp [hv']
      · simp [h]
    · simp
  simp only [InfinitesimalGaugeAlgebra.single]
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hs]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun b => ?_)
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · simp

theorem adjointAction_mulSingle_single_of_ne (i j : Fin r) (hij : i ≠ j) (p v : ℍ) (hv : v.re = 0) :
    InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.mulSingle i p : GaugeAmbientAlgebra r s) (InfinitesimalGaugeAlgebra.single j v) = InfinitesimalGaugeAlgebra.single j v := by
  rw [adjointAction_single _ _ _ hv]
  simp [GaugeAmbientAlgebra.mulSingle, Pi.mulSingle_apply, Ne.symm hij]

end IdempotentBlockMap
end MonopoleEquations
