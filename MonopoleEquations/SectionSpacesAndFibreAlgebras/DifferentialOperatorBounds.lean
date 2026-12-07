import MonopoleEquations.SectionSpacesAndFibreAlgebras.DifferentialOperatorJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DifferentialOperatorBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem continuousOn_jetNormSq_of_contDiffOn (hJ : LocalJetEstimates) {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContinuousOn (jetNormSq k f) K :=
  ((hJ W W W K U k hK hU hKU).2.2.2.2 f f hf hf).1.mono hKU

theorem exists_jetNormSq_le_succ_of_firstOrder (hJ : LocalJetEstimates) (K : CompactShrinking 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {A : 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')} {B : 𝒜.LocalFamily (W →L[ℝ] W')}
    (hA : 𝒜.IsSmooth A) (hB : 𝒜.IsSmooth B) (hR : IsFirstOrderRepresentedBy P A B) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, K.jetNormSq k (P u).1 ≤ C * K.jetNormSq (k + 1) u.1 := by
  refine exists_sum_le_mul_sum_of_forall_le (p := fun a (u : κ.smoothSections) => integralJetNormSq (K.compactPiece a) k ((P u).1 a))
    (q := fun a (u : κ.smoothSections) => integralJetNormSq (K.compactPiece a) (k + 1) (u.1 a)) (fun _ _ => integralJetNormSq_nonneg _ _ _) fun a => ?_
  obtain ⟨C, hC⟩ := (hJ W W' W' (K.compactPiece a) (𝒜.chartTarget a) k (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a)).2.1
    (A a) (B a) (hA a) (hB a)
  refine ⟨C, fun u => ?_⟩
  have hu := u.2.1.1 a
  have hPu := (P u).2.1.1 a
  refine integralJetNormSq_le_mul_of_forall_le (K.isCompact a) (continuousOn_jetNormSq_of_contDiffOn hJ (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a) hPu k)
    (continuousOn_jetNormSq_of_contDiffOn hJ (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a) hu (k + 1)) fun x hx => ?_
  rw [jetNormSq_congr_of_eqOn (g := firstOrderOp (A a) (B a) (u.1 a)) (isOpen_chartTarget a) (hR u a) (K.subset_chartTarget a hx) k]
  exact hC _ hu x hx

theorem exists_jetNormSq_le_of_zeroOrder (hJ : LocalJetEstimates) (K : CompactShrinking 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {B : 𝒜.LocalFamily (W →L[ℝ] W')} (hB : 𝒜.IsSmooth B)
    (hR : ∀ u : κ.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, (P u).1 a x = B a x (u.1 a x)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, K.jetNormSq k (P u).1 ≤ C * K.jetNormSq k u.1 := by
  refine exists_sum_le_mul_sum_of_forall_le (p := fun a (u : κ.smoothSections) => integralJetNormSq (K.compactPiece a) k ((P u).1 a))
    (q := fun a (u : κ.smoothSections) => integralJetNormSq (K.compactPiece a) k (u.1 a)) (fun _ _ => integralJetNormSq_nonneg _ _ _) fun a => ?_
  obtain ⟨C, hC⟩ := (hJ W W' W' (K.compactPiece a) (𝒜.chartTarget a) k (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a)).1 (B a) (hB a)
  refine ⟨C, fun u => ?_⟩
  have hu := u.2.1.1 a
  have hPu := (P u).2.1.1 a
  refine integralJetNormSq_le_mul_of_forall_le (K.isCompact a) (continuousOn_jetNormSq_of_contDiffOn hJ (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a) hPu k)
    (continuousOn_jetNormSq_of_contDiffOn hJ (K.isCompact a) (isOpen_chartTarget a) (K.subset_chartTarget a) hu k) fun x hx => ?_
  rw [jetNormSq_congr_of_eqOn (g := fun y => B a y (u.1 a y)) (isOpen_chartTarget a) (hR u a) (K.subset_chartTarget a hx) k]
  exact hC _ hu x hx

theorem isBoundedLinear_of_jetNormSq_le {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (K : CompactShrinking 𝒜) {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {j k : ℕ}
    (h : ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, K.jetNormSq k (P u).1 ≤ C * K.jetNormSq j u.1) : σ.IsBoundedLinear σ' j k P := by
  obtain ⟨C, hC0, hC⟩ := h
  obtain ⟨C₁, h₁, hc₁⟩ := hσ K j
  obtain ⟨C₂, h₂, hc₂⟩ := hσ' K k
  refine isBoundedLinear_of_inner_self_le (C := C₂ * (C * C₁)) (by positivity) fun u => ?_
  calc σ'.innerForm k (P u) (P u) ≤ C₂ * K.jetNormSq k (P u).1 := (hc₂ (P u)).1
    _ ≤ C₂ * (C * K.jetNormSq j u.1) := mul_le_mul_of_nonneg_left (hC u) h₂.le
    _ ≤ C₂ * (C * (C₁ * σ.innerForm j u u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc₁ u).2 hC0) h₂.le
    _ = C₂ * (C * C₁) * σ.innerForm j u u := by ring

def symbolCoeff (γ : Fin 4 → W →L[ℝ] W') (i : Fin 4) : RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] W) →L[ℝ] W' :=
  (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] W) W W' (γ i)) ∘L (ContinuousLinearMap.apply ℝ W)
def frameSymbol (e : Frame) (γ : Fin 4 → W →L[ℝ] W') : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W' :=
  fun x => ∑ i, symbolCoeff γ i (e.basisVector i x)

theorem frameSymbol_apply (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (x : RealFourSpace) (L : RealFourSpace →L[ℝ] W) :
    frameSymbol e γ x L = ∑ i, γ i (L (e.basisVector i x)) := by
  simp [frameSymbol, symbolCoeff]

theorem contDiffOn_frameSymbol {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (γ : Fin 4 → W →L[ℝ] W') :
    ContDiffOn ℝ ∞ (frameSymbol e γ) U := by
  refine ContDiffOn.sum fun i _ => (symbolCoeff γ i).contDiff.comp_contDiffOn ?_
  exact he.contDiffOn.clm_apply contDiffOn_const

end
end DifferentialOperatorBounds

open DifferentialOperatorBounds in
theorem coordinateScaleDifferentialBounds_of_interiorEllipticEstimate [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact InteriorEllipticEstimate] : CoordinateScaleDifferentialBounds := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ _ W' _ _ _ κ' _ σ σ' hσ hσ' P k
  have hS : AtlasShrinkingExists := Fact.out
  have hJ : LocalJetEstimates := Fact.out
  have hE : InteriorEllipticEstimate := Fact.out
  obtain ⟨K⟩ := (hS X 𝒜).2.1
  obtain ⟨K', hN⟩ := (hS X 𝒜).2.2.1 K
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B, hA, hB, hR⟩
    exact isBoundedLinear_of_jetNormSq_le hσ hσ' K (exists_jetNormSq_le_succ_of_firstOrder hJ K hA hB hR k)
  · rintro ⟨B, hB, hR⟩
    exact isBoundedLinear_of_jetNormSq_le hσ hσ' K (exists_jetNormSq_le_of_zeroOrder hJ K hB hR k)
  · rintro G ⟨γ, B, hB, hcl, hP⟩
    refine ⟨⟨fun a => frameSymbol (G.frame a) γ, B, fun a => contDiffOn_frameSymbol (G.frame_isSmoothOn a) γ, hB, ?_⟩, ?_⟩
    · intro u a x hx
      rw [hP u a x hx]
      simp only [firstOrderOp, frameSymbol_apply, Frame.directionalDeriv]
    · obtain ⟨C, hC0, hC⟩ := exists_sum_le_mul_sum_of_forall_le
        (p := fun a (u : κ.smoothSections) => integralJetNormSq (K.compactPiece a) (k + 1) (u.1 a))
        (q := fun a (u : κ.smoothSections) => integralJetNormSq (K'.compactPiece a) k ((P u).1 a) + integralJetNormSq (K'.compactPiece a) k (u.1 a))
        (fun _ _ => add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _)) fun a => by
          obtain ⟨C, hC⟩ := hE W W' (K.compactPiece a) (K'.compactPiece a) (𝒜.chartTarget a) k (G.frame a) γ (B a) (hN a) (G.frame_isSmoothOn a)
            (hB a) hcl
          refine ⟨C, fun u => ?_⟩
          have h := hC (u.1 a) (u.2.1.1 a)
          rwa [integralJetNormSq_congr_of_eqOn (K'.isCompact a) (isOpen_chartTarget a) (K'.subset_chartTarget a)
            (g := (P u).1 a) (fun x hx => (hP u a x hx).symm) k] at h
      obtain ⟨C₁, h₁, hc₁⟩ := hσ K (k + 1)
      obtain ⟨C₂, h₂, hc₂⟩ := hσ' K' k
      obtain ⟨C₃, h₃, hc₃⟩ := hσ K' k
      refine exists_levelNorm_succ_le_of_inner_self_le (C := C₁ * C * (C₂ + C₃)) (by positivity) fun u => ?_
      have ha := levelInner_self_nonneg σ' k (P u)
      have hb := levelInner_self_nonneg σ k u
      have hsum : K.jetNormSq (k + 1) u.1 ≤ C * (K'.jetNormSq k (P u).1 + K'.jetNormSq k u.1) := by
        have := hC u
        rwa [Finset.sum_add_distrib] at this
      have hle : K'.jetNormSq k (P u).1 + K'.jetNormSq k u.1 ≤
          (C₂ + C₃) * (σ'.innerForm k (P u) (P u) + σ.innerForm k u u) := by
        have h2 := (hc₂ (P u)).2
        have h3 := (hc₃ u).2
        nlinarith [mul_nonneg h₂.le hb, mul_nonneg h₃.le ha]
      calc σ.innerForm (k + 1) u u ≤ C₁ * K.jetNormSq (k + 1) u.1 := (hc₁ u).1
        _ ≤ C₁ * (C * (K'.jetNormSq k (P u).1 + K'.jetNormSq k u.1)) := mul_le_mul_of_nonneg_left hsum h₁.le
        _ ≤ C₁ * (C * ((C₂ + C₃) * (σ'.innerForm k (P u) (P u) + σ.innerForm k u u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC0) h₁.le
        _ = C₁ * C * (C₂ + C₃) * (σ'.innerForm k (P u) (P u) + σ.innerForm k u u) := by ring

instance instFactCoordinateScaleDifferentialBounds [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact InteriorEllipticEstimate] :
    Fact CoordinateScaleDifferentialBounds := ⟨coordinateScaleDifferentialBounds_of_interiorEllipticEstimate⟩

end MonopoleEquations
