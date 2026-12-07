import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CountableChartCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def projFirstCoordsCLM (d j : ℕ) (h : d ≤ j) : StandardInnerSpace j →L[ℝ] StandardInnerSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => WithLp.toLp 2 fun i => ζ (Fin.castLE h i)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }

def zeroExtend (d j : ℕ) (x : StandardInnerSpace d) : StandardInnerSpace j :=
  WithLp.toLp 2 fun i : Fin j => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0

lemma proj_embed_eq {d j : ℕ} (h : d ≤ j) (x : StandardInnerSpace d) : projFirstCoordsCLM d j h (zeroExtend d j x) = x := by
  ext i
  simp [projFirstCoordsCLM, zeroExtend]

lemma uniformlyContinuousFamily_image_comp_of_leftInverse {A A' W : Type} [PseudoMetricSpace A] [PseudoMetricSpace A'] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {D : Set A} {U : Set RealFourSpace} {f : A → RealFourSpace → W} (hf : IteratedFDerivTwoDistBoundedOnCompacts D U f) (L : A → A')
    (π : A' → A) (K : NNReal) (hπ : LipschitzWith K π) (hLπ : ∀ x ∈ D, π (L x) = x) :
    IteratedFDerivTwoDistBoundedOnCompacts (L '' D) U (fun ζ => f (π ζ)) := by
  intro L' hL' hc
  obtain ⟨C, hC⟩ := hf L' hL' hc
  refine ⟨max C 0 * K, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ y hy k hk
  have e1 := hLπ x hx
  have e2 := hLπ x' hx'
  beta_reduce
  rw [e1, e2]
  calc _ ≤ C * dist x x' := hC x hx x' hx' y hy k hk
    _ ≤ max C 0 * dist x x' := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    _ = max C 0 * dist (π (L x)) (π (L x')) := by rw [e1, e2]
    _ ≤ max C 0 * (K * dist (L x) (L x')) :=
        mul_le_mul_of_nonneg_left (hπ.dist_le_mul _ _) (le_max_right _ _)
    _ = _ := by ring

lemma hasBoundedDistortionLocalChart_mono {v₀ : TwoChartConnection r s} {P : QuaternionicRepresentation r s V} {Q Q' : TwoChartConnection r s → Prop} {d : ℕ}
    (h : v₀.HasBoundedDistortionLocalChart P Q d) (hQ : ∀ v, v.IsSmoothAntiSelfDual → Q' v → Q v) : v₀.HasBoundedDistortionLocalChart P Q' d := by
  obtain ⟨m, D, c, o, hb, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨m, D, c, o, hb, h1, h2, h3, h4, h5, fun ι l v hv hg hA0 hA1 =>
    h6 ι l v (hv.mono fun n hn => ⟨hn.1, hQ _ hn.1 hn.2⟩) hg hA0 hA1⟩

lemma bubbleCountableDistControlledCover_mono {P : QuaternionicRepresentation r s V} {Q Q' : TwoChartConnection r s → Prop} {j : ℕ} (h : BubbleCountableDistControlledCover P Q j)
    (hQ : ∀ v, v.IsSmoothAntiSelfDual → Q' v → Q v) : BubbleCountableDistControlledCover P Q' j := by
  obtain ⟨I, hI, m, g, D, c, o, hp, hc⟩ := h
  exact ⟨I, hI, m, g, D, c, o, hp, fun v hv hq => hc v hv (hQ v hv hq)⟩

lemma bubbleCountableDistControlledCover_iUnion {P : QuaternionicRepresentation r s V} {κ : Type} [Countable κ] {j : ℕ} (Q : κ → TwoChartConnection r s → Prop)
    (h : ∀ k, BubbleCountableDistControlledCover P (Q k) j) : BubbleCountableDistControlledCover P (fun v => ∃ k, Q k v) j := by
  choose I hI m g D c o hprop hcov using h
  have := hI
  refine ⟨Σ k, I k, inferInstance, fun i => m i.1 i.2, fun i => g i.1 i.2, fun i => D i.1 i.2,
    fun i => c i.1 i.2, fun i => o i.1 i.2, fun i => hprop i.1 i.2, ?_⟩
  rintro v hv ⟨k, hk⟩
  obtain ⟨i, x, hx, h0, h1, hiso⟩ := hcov k v hv hk
  exact ⟨⟨k, i⟩, x, hx, h0, h1, hiso⟩

end CountableChartCover
end MonopoleEquations
