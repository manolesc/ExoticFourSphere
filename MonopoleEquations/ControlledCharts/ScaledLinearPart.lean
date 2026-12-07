import MonopoleEquations.ControlledCharts.RescaledChartCoercivity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

def scaledLinearPart [Fact OrthogonalComplexStructureFacts] (ρ : ℝ) : RealFourSpace →L[ℝ] ℝ × ComplexTwoSpace := (0 : RealFourSpace →L[ℝ] ℝ).prod (ρ • realFourSpaceToComplexPairCLM)

theorem add_scaledLinearPart_apply [Fact OrthogonalComplexStructureFacts] (ρ : ℝ) (i : ℝ × ComplexTwoSpace) (x : RealFourSpace) : i + scaledLinearPart ρ x = (i.1, i.2 + ρ • realFourSpaceToComplexPair x) := by
  ext <;> simp [scaledLinearPart, realFourSpaceToComplexPairCLM_apply]

theorem add_scaledLinearPart_sub_add_scaledLinearPart [Fact OrthogonalComplexStructureFacts] (ρ : ℝ) (i : ℝ × ComplexTwoSpace) (x : RealFourSpace) :
    (i + scaledLinearPart ρ x) - (((0 : ℝ), i.2) + scaledLinearPart ρ x) = ((i.1, 0) : ℝ × ComplexTwoSpace) := by
  simp only [add_scaledLinearPart_apply, Prod.mk_sub_mk, sub_zero, sub_self]

theorem exists_iteratedFDeriv_bounds_rescaled_time [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] (F : ℝ × ComplexTwoSpace → ℝ) (K K' : Set ComplexTwoSpace)
    (t0 ρ ℓ0 R : ℝ) (hK : K ⊆ closedBall 0 R) (hR : 0 ≤ R) (ht0 : 0 ≤ t0) (hK' : IsCompact K')
    (hρδ : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ u ∈ K, u + ρ • realFourSpaceToComplexPair x ∈ K')
    (hF : ∀ z ∈ Icc 0 t0 ×ˢ K', IsSmoothNear F z) :
    ∃ CB CD : ℝ, 0 ≤ CD ∧ ∀ t ∈ Icc 0 t0, ∀ u ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 1,
      IsSmoothNear (fun y => F (t, u + ρ • realFourSpaceToComplexPair y) + ℓ0) x ∧
      (∀ j ≤ 16, ‖iteratedFDeriv ℝ j (fun y => F (t, u + ρ • realFourSpaceToComplexPair y) + ℓ0) x‖ ≤ CB) ∧
      ‖iteratedFDeriv ℝ 2 (fun y => F (t, u + ρ • realFourSpaceToComplexPair y) - F (0, u + ρ • realFourSpaceToComplexPair y)) x‖ ≤ CD * t := by
  let ι := {i : ℝ × ComplexTwoSpace // i.1 ∈ Icc 0 t0 ∧ i.2 ∈ K}
  let S : ι → Set RealFourSpace := fun _ => ball 0 1
  have hUB : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have hUC : UniformDerivBoundsClosedUnderComp := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderAlgebra at hUB
  unfold UniformDerivBoundsClosedUnderComp at hUC
  have hU := hUB (ι := ι) (E := RealFourSpace) (A := ℝ × ComplexTwoSpace) (B := ℝ) (D := ℝ) 16 S
    (fun _ => 1) (fun _ => 1)
  have hU' := hUB (ι := ι) (E := RealFourSpace) (A := ℝ) (B := ℝ) (D := ℝ) 16 S
    (fun _ => 1) (fun _ => 1)
  have hUw := hUB (ι := ι) (E := RealFourSpace) (A := ℝ × ComplexTwoSpace) (B := ℝ) (D := ℝ) 16 S
    (fun i => i.1.1) (fun _ => 1)
  have hC := hUC (ι := ι) (E := RealFourSpace) (A := ℝ × ComplexTwoSpace) (B := ℝ) 16 S (fun i => i.1.1)
  have hC1 := hUC (ι := ι) (E := RealFourSpace) (A := ℝ × ComplexTwoSpace) (B := ℝ) 16 S (fun _ => 1)
  have hnorm : ∀ i : ι, ‖i.1‖ ≤ t0 + R ∧ ‖((0 : ℝ), i.1.2)‖ ≤ t0 + R := by
    intro i
    have h1 : |i.1.1| ≤ t0 := by rw [abs_of_nonneg i.2.1.1]; exact i.2.1.2
    have h2 : ‖i.1.2‖ ≤ R := by simpa using hK i.2.2
    constructor
    · exact norm_prod_le_iff.2 ⟨by simpa using by linarith, by linarith⟩
    · exact norm_prod_le_iff.2 ⟨by simpa using by linarith, by linarith⟩
  have aff : ∀ c : ι → ℝ × ComplexTwoSpace, (∀ i, ‖c i‖ ≤ t0 + R) →
      HasUniformDerivBounds 16 S (fun _ => 1) (fun i x => c i + scaledLinearPart ρ x) := by
    intro c hc
    refine hU.2.1 c (fun _ => scaledLinearPart ρ) ⟨t0 + R + ‖scaledLinearPart ρ‖, fun i => ⟨by nlinarith [norm_nonneg (scaledLinearPart ρ)],
      fun x hx => ?_⟩⟩ (fun _ => zero_le_one)
    have hx0 : x ∈ ball (0 : RealFourSpace) 1 := hx
    have hx' : ‖x‖ < 1 := by simpa using hx0
    calc ‖c i + scaledLinearPart ρ x‖ ≤ ‖c i‖ + ‖scaledLinearPart ρ x‖ := norm_add_le _ _
      _ ≤ (t0 + R) + ‖scaledLinearPart ρ‖ * ‖x‖ := add_le_add (hc i) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (t0 + R + ‖scaledLinearPart ρ‖) * 1 := by nlinarith [norm_nonneg (scaledLinearPart ρ), norm_nonneg x]
  have hg := aff (fun i => i.1) (fun i => (hnorm i).1)
  have hg0 := aff (fun i => ((0 : ℝ), i.1.2)) (fun i => (hnorm i).2)
  have hmaps : ∀ i : ι, MapsTo (fun x => i.1 + scaledLinearPart ρ x) (S i) (Icc 0 t0 ×ˢ K') := by
    intro i x hx; show i.1 + scaledLinearPart ρ x ∈ _; rw [add_scaledLinearPart_apply]; exact ⟨i.2.1, hρδ x hx _ i.2.2⟩
  have hmaps0 : ∀ i : ι, MapsTo (fun x => ((0 : ℝ), i.1.2) + scaledLinearPart ρ x) (S i) (Icc 0 t0 ×ˢ K') := by
    intro i x hx; show ((0 : ℝ), i.1.2) + scaledLinearPart ρ x ∈ _; rw [add_scaledLinearPart_apply]; exact ⟨⟨le_rfl, ht0⟩, hρδ x hx _ i.2.2⟩
  have hdiff : HasUniformDerivBounds 16 S (fun i => i.1.1)
      (fun i x => (i.1 + scaledLinearPart ρ x) - (((0 : ℝ), i.1.2) + scaledLinearPart ρ x)) := by
    have e : (fun (i : ι) (x : RealFourSpace) => (i.1 + scaledLinearPart ρ x) - (((0 : ℝ), i.1.2) + scaledLinearPart ρ x)) =
        fun i _ => ((i.1.1, 0) : ℝ × ComplexTwoSpace) := by
      funext i x; exact add_scaledLinearPart_sub_add_scaledLinearPart ρ i.1 x
    rw [e]
    refine hUw.1 (fun i => ((i.1.1, 0) : ℝ × ComplexTwoSpace)) ⟨1, fun i => ?_⟩ (fun i => i.2.1.1)
    rw [one_mul]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · simp [abs_of_nonneg i.2.1.1]
    · simpa using i.2.1.1
  have hK2 : IsCompact (Icc 0 t0 ×ˢ K') := isCompact_Icc.prod hK'
  obtain ⟨hFg, hFd⟩ := hC.2.1 (Icc 0 t0 ×ˢ K') F (fun i x => i.1 + scaledLinearPart ρ x)
    (fun i x => ((0 : ℝ), i.1.2) + scaledLinearPart ρ x) hK2 hF hg hmaps
  have hFg1 := (hC1.2.1 (Icc 0 t0 ×ˢ K') F (fun i x => i.1 + scaledLinearPart ρ x)
    (fun i x => ((0 : ℝ), i.1.2) + scaledLinearPart ρ x) hK2 hF hg hmaps).1
  have hd := hFd hg0 hmaps0 hdiff
  have hconst : HasUniformDerivBounds 16 S (fun _ => 1) (fun (_ : ι) (_ : RealFourSpace) => ℓ0) :=
    hU'.1 (fun _ => ℓ0) ⟨|ℓ0|, fun i => by simp⟩ (fun _ => zero_le_one)
  have hsum := (hU'.2.2.2.2.2.2.2.1 _ _ hFg1 hconst).1
  obtain ⟨hsm, CB, -, hCB⟩ := hsum
  obtain ⟨-, CD, hCD0, hCD⟩ := hd
  refine ⟨CB, CD, hCD0, fun t ht u hu x hx => ?_⟩
  let i : ι := ⟨(t, u), ht, hu⟩
  have e1 : (fun y => F (t, u + ρ • realFourSpaceToComplexPair y) + ℓ0) = fun y => (F ∘ fun x => i.1 + scaledLinearPart ρ x) y + ℓ0 := by
    funext y; show _ = F (i.1 + scaledLinearPart ρ y) + ℓ0; rw [add_scaledLinearPart_apply]
  have e2 : (fun y => F (t, u + ρ • realFourSpaceToComplexPair y) - F (0, u + ρ • realFourSpaceToComplexPair y)) =
      fun y => F (i.1 + scaledLinearPart ρ y) - F (((0 : ℝ), i.1.2) + scaledLinearPart ρ y) := by
    funext y; rw [add_scaledLinearPart_apply, add_scaledLinearPart_apply]
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · rw [e1]; exact hsm i x hx
  · rw [e1]; simpa using hCB i x hx j hj
  · rw [e2]; exact hCD i x hx 2 (by norm_num)

end MonopoleEquations.RescaledHolomorphicChart

namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem exists_iteratedFDeriv_sub_bound_rescaled [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] (f : ComplexTwoSpace → ℝ) (K K' : Set ComplexTwoSpace) (ρ R : ℝ)
    (hK : K ⊆ closedBall 0 R) (hR : 0 ≤ R) (hK' : IsCompact K')
    (hρδ : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ u ∈ K, u + ρ • realFourSpaceToComplexPair x ∈ K') (hf : ∀ v ∈ K', IsSmoothNear f v) :
    ∃ CL : ℝ, ∀ u ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (fun y => f (u + ρ • realFourSpaceToComplexPair y)) x ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => f (u + ρ • realFourSpaceToComplexPair y) - f u) x‖ ≤ CL := by
  let ι := {u : ComplexTwoSpace // u ∈ K}
  let S : ι → Set RealFourSpace := fun _ => ball 0 1
  have hUB : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have hUC : UniformDerivBoundsClosedUnderComp := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderAlgebra at hUB
  unfold UniformDerivBoundsClosedUnderComp at hUC
  have hUv := hUB (ι := ι) (E := RealFourSpace) (A := ComplexTwoSpace) (B := ℝ) (D := ℝ) 12 S (fun _ => 1) (fun _ => 1)
  have hUr := hUB (ι := ι) (E := RealFourSpace) (A := ℝ) (B := ℝ) (D := ℝ) 12 S (fun _ => 1) (fun _ => 1)
  have hC := hUC (ι := ι) (E := RealFourSpace) (A := ComplexTwoSpace) (B := ℝ) 12 S (fun _ => 1)
  clear hUB hUC
  let Lv : RealFourSpace →L[ℝ] ComplexTwoSpace := ρ • realFourSpaceToComplexPairCLM
  have hLv : ∀ x, Lv x = ρ • realFourSpaceToComplexPair x := fun x => by simp [Lv, realFourSpaceToComplexPairCLM_apply]
  have hg : HasUniformDerivBounds 12 S (fun _ => 1) (fun i x => i.1 + Lv x) := by
    refine hUv.2.1 (fun i => i.1) (fun _ => Lv) ⟨R + ‖Lv‖, fun i => ⟨by nlinarith [norm_nonneg Lv],
      fun x hx => ?_⟩⟩ (fun _ => zero_le_one)
    have hx0 : x ∈ ball (0 : RealFourSpace) 1 := hx
    have hx' : ‖x‖ < 1 := by simpa using hx0
    have hi : ‖i.1‖ ≤ R := by simpa using hK i.2
    calc ‖i.1 + Lv x‖ ≤ ‖i.1‖ + ‖Lv x‖ := norm_add_le _ _
      _ ≤ R + ‖Lv‖ * ‖x‖ := add_le_add hi (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (R + ‖Lv‖) * 1 := by nlinarith [norm_nonneg Lv, norm_nonneg x]
  have hmaps : ∀ i : ι, MapsTo (fun x => i.1 + Lv x) (S i) K' := by
    intro i x hx; show i.1 + Lv x ∈ K'; rw [hLv]; exact hρδ x hx _ i.2
  have hFg := (hC.2.1 K' f (fun i x => i.1 + Lv x) (fun i x => i.1 + Lv x) hK' hf hg hmaps).1
  obtain ⟨hsm0, C0, hC00, hC0⟩ := hFg
  have hfu : ∀ i : ι, ‖f i.1‖ ≤ C0 * 1 := by
    intro i
    have := hC0 i 0 (by simp [S]) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  have hconst : HasUniformDerivBounds 12 S (fun _ => 1) (fun (i : ι) (_ : RealFourSpace) => f i.1) :=
    hUr.1 (fun i => f i.1) ⟨C0, hfu⟩ (fun _ => zero_le_one)
  have hsub := (hUr.2.2.2.2.2.2.2.1 (fun i => f ∘ fun x => i.1 + Lv x) _ ⟨hsm0, C0, hC00, hC0⟩ hconst).2
  obtain ⟨-, CL, -, hCL⟩ := hsub
  refine ⟨CL, fun u hu x hx => ?_⟩
  let i : ι := ⟨u, hu⟩
  have e1 : (fun y => f (u + ρ • realFourSpaceToComplexPair y)) = f ∘ fun x => i.1 + Lv x := by
    funext y; show f (u + ρ • realFourSpaceToComplexPair y) = f (u + Lv y); rw [hLv]
  have e2 : (fun y => f (u + ρ • realFourSpaceToComplexPair y) - f u) = fun y => (f ∘ fun x => i.1 + Lv x) y - f i.1 := by
    funext y; show f (u + ρ • realFourSpaceToComplexPair y) - f u = f (u + Lv y) - f u; rw [hLv]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [e1]; exact hsm0 i x hx
  · rw [e2]; simpa using hCL i x hx j hj

end MonopoleEquations.RescaledHolomorphicChart
