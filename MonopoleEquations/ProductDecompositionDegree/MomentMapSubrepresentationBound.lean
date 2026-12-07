import MonopoleEquations.ProductDecompositionDegree.MomentMapOrthogonalBlocks
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.BlockMomentMapCoercivity
variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}

def ambientRestrictCLM (σ : Fin s' → Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s' :=
  (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ)).prod
    ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) (σ b)) ∘L
      ContinuousLinearMap.snd ℝ (Fin r → ℍ) (Fin s → ℂ))

theorem sum_map_id_injective (σ : Fin s' → Fin s) (hσ : Function.Injective σ) :
    Function.Injective (Sum.map id σ : GaugeAlgebraBasisIndex r s' → GaugeAlgebraBasisIndex r s) :=
  Sum.map_injective.2 ⟨Function.injective_id, hσ⟩

theorem restrict_basisVector_sum_map (σ : Fin s' → Fin s) (hσ : Function.Injective σ) (α : GaugeAlgebraBasisIndex r s') :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (Sum.map id σ α)) = InfinitesimalGaugeAlgebra.basisVector α := by
  ext β
  simp only [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
  simp [piLpCLM, piLpProj, (sum_map_id_injective σ hσ).eq_iff]

theorem infinitesimalAction_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (ξ : InfinitesimalGaugeAlgebra r s) (v : V') :
    P.infinitesimalAction ξ (ι v) = ι (P'.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) v) := by
  have e1 : (fun g => P.groupAction g (ι v)) = fun g => ι (P'.groupAction (ambientRestrictCLM σ g) v) :=
    funext fun g => h.groupAction_incl g v
  have h1 : HasFDerivAt (fun g => P.groupAction g (ι v))
      ((ContinuousLinearMap.apply ℝ V (ι v)) ∘L fderiv ℝ P.groupAction 1) 1 :=
    (ContinuousLinearMap.apply ℝ V (ι v)).hasFDerivAt.comp 1 (QuaternionicActionDerivative.hasFDerivAt_groupAction hP 1)
  have h2 : HasFDerivAt (fun g => ι (P'.groupAction (ambientRestrictCLM σ g) v))
      (ι ∘L (ContinuousLinearMap.apply ℝ V' v) ∘L fderiv ℝ P'.groupAction (ambientRestrictCLM σ 1) ∘L ambientRestrictCLM σ) 1 :=
    ι.hasFDerivAt.comp 1 ((ContinuousLinearMap.apply ℝ V' v).hasFDerivAt.comp 1
      ((QuaternionicActionDerivative.hasFDerivAt_groupAction hP' (ambientRestrictCLM σ 1)).comp 1 (ambientRestrictCLM σ).hasFDerivAt))
  rw [← e1] at h2
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  exact this

theorem polarizedMomentMap_inclusion_sum_map (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (a : Fin 3) (v w : V')
    (α : GaugeAlgebraBasisIndex r s') : P.polarizedMomentMap a (ι v) (ι w) (Sum.map id σ α) = P'.polarizedMomentMap a v w α := by
  rw [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionicRepresentation.polarizedMomentMap_apply, infinitesimalAction_inclusion hP hP' h, restrict_basisVector_sum_map σ h.injective_factorIndex, h.quaternionMul_incl, h.inner_incl_eq_inner_proj, h.proj_incl]

theorem norm_inclusion (h : IsSubrepresentation P' P σ ι ρ) (v : V') : ‖ι v‖ = ‖v‖ := by
  have e : ⟪ι v, ι v⟫ = ⟪v, v⟫ := by rw [h.inner_incl_eq_inner_proj, h.proj_incl]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e

theorem weightedMomentMapNormSq_le_inclusion (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (v : V') :
    P'.weightedMomentMapNormSq 1 v ≤ P.weightedMomentMapNormSq 1 (ι v) := by
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  refine Finset.sum_le_sum fun a _ => ?_
  have e : ∀ α : GaugeAlgebraBasisIndex r s', (1 : GaugeFactor r s' → ℝ) α.factor * (P'.momentMap v a α) ^ 2 =
      (fun β : GaugeAlgebraBasisIndex r s => (1 : GaugeFactor r s → ℝ) β.factor * (P.momentMap (ι v) a β) ^ 2) (Sum.map id σ α) := by
    intro α; simp only [Pi.one_apply, one_mul, QuaternionicRepresentation.momentMap, polarizedMomentMap_inclusion_sum_map hP hP' h]
  have hi := Finset.sum_image (s := (Finset.univ : Finset (GaugeAlgebraBasisIndex r s'))) (g := Sum.map id σ)
    (f := fun β : GaugeAlgebraBasisIndex r s => (1 : GaugeFactor r s → ℝ) β.factor * (P.momentMap (ι v) a β) ^ 2)
    (fun x _ y _ hxy => sum_map_id_injective σ h.injective_factorIndex hxy)
  rw [Finset.sum_congr rfl fun α _ => e α, ← hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun β _ _ => by simp only [Pi.one_apply, one_mul]; positivity

theorem mul_sq_sq_norm_le_weightedMomentMapNormSq_of_isSubrepresentation [FiniteDimensional ℝ V'] (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ)
    {c : ℝ} (hb : ∀ v, c * ‖v‖ ^ 4 ≤ P'.weightedMomentMapNormSq 1 v) (u : V) (hu : ι (ρ u) = u) :
    c * (‖u‖ ^ 2) ^ 2 ≤ P.weightedMomentMapNormSq 1 u := by
  have h1 := hb (ρ u)
  have h2 := weightedMomentMapNormSq_le_inclusion hP hP' h (ρ u)
  rw [hu] at h2
  have hn : ‖ρ u‖ = ‖u‖ := by rw [← norm_inclusion h, hu]
  rw [hn] at h1
  calc c * (‖u‖ ^ 2) ^ 2 = c * ‖u‖ ^ 4 := by ring
    _ ≤ _ := h1.trans h2

end MonopoleEquations.BlockMomentMapCoercivity
