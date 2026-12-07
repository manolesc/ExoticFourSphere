import MonopoleEquations.BubbleTreeModels.FrameChangeSampleFunctional
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLinearity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem entry_matrixToCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    StandardInnerSpaceEnd.entry (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A) i j = A i j := by
  simp [StandardInnerSpaceEnd.entry]

theorem exists_matrixToCLM_eq {k : ℕ} (g : StandardInnerSpaceEnd k) : ∃ A, Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A = g :=
  ⟨_, StarAlgEquiv.apply_symm_apply _ g⟩

theorem apply_eq_sum_entry_mul {k : ℕ} (g : StandardInnerSpaceEnd k) (x : StandardInnerSpace k) (i : Fin k) : g x i = ∑ j, g.entry i j * x j := by
  obtain ⟨A, rfl⟩ := exists_matrixToCLM_eq g
  simp [entry_matrixToCLM, Matrix.mulVec, dotProduct]

theorem sum_entry_mul_entry_rows_of_mem_unitary {k : ℕ} {g : StandardInnerSpaceEnd k} (hg : g ∈ unitary (StandardInnerSpaceEnd k)) (i j : Fin k) :
    ∑ a, g.entry i a * g.entry j a = if i = j then 1 else 0 := by
  obtain ⟨A, rfl⟩ := exists_matrixToCLM_eq g
  have h0 : A * star A = 1 := by
    let E : Matrix (Fin k) (Fin k) ℝ ≃⋆ₐ[ℝ] StandardInnerSpaceEnd k := Matrix.toEuclideanCLM
    have hm : E (A * star A) = E A * E (star A) := map_mul E A (star A)
    have hs : E (star A) = star (E A) := map_star E A
    have h2 : E (A * star A) = E 1 := by rw [hm, hs, map_one]; exact Unitary.mul_star_self_of_mem hg
    exact E.injective h2
  have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i j) h0
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] at h1
  simp only [entry_matrixToCLM]
  simpa using h1

theorem sum_entry_mul_entry_cols_of_mem_unitary {k : ℕ} {g : StandardInnerSpaceEnd k} (hg : g ∈ unitary (StandardInnerSpaceEnd k)) (i j : Fin k) :
    ∑ a, g.entry a i * g.entry a j = if i = j then 1 else 0 := by
  obtain ⟨A, rfl⟩ := exists_matrixToCLM_eq g
  have h0 : star A * A = 1 := by
    let E : Matrix (Fin k) (Fin k) ℝ ≃⋆ₐ[ℝ] StandardInnerSpaceEnd k := Matrix.toEuclideanCLM
    have hm : E (star A * A) = E (star A) * E A := map_mul E (star A) A
    have hs : E (star A) = star (E A) := map_star E A
    have h2 : E (star A * A) = E 1 := by rw [hm, hs, map_one]; exact Unitary.star_mul_self_of_mem hg
    exact E.injective h2
  have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i j) h0
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] at h1
  simp only [entry_matrixToCLM]
  simpa using h1

theorem matrixToCLM_mem_unitary_of_orthonormal_rows {k : ℕ} (c : Fin k → Fin k → ℝ)
    (h : ∀ i j, ∑ a, c i a * c j a = if i = j then 1 else 0) :
    Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (Matrix.of c) ∈ unitary (StandardInnerSpaceEnd k) := by
  refine Unitary.map_mem _ (Matrix.mem_unitaryGroup_iff.2 ?_)
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h i j

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (h : 𝒜.IsContinuous f) (c : ℝ) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [h.1 a b x hx], fun a => continuousOn_const.mul (h.2 a)⟩

theorem isContinuous_inner_of_mem_smoothSections [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (G : OrthonormalFrameMetric 𝒜)
    {u w : 𝒜.LocalFamily V} (hu : u ∈ B.negativeActionCocycle.smoothSections) (hw : w ∈ B.negativeActionCocycle.smoothSections) : 𝒜.IsContinuous fun a x => ⟪u a x, w a x⟫ := by
  have hb : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hc : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  exact ((hc G B.negativeActionCocycle B.negativeActionCocycle).isSmooth_inner (hb (B := B) B.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle hu.1 hw.1).1

theorem integral_sum_mul [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {k : ℕ} {f : Fin k → 𝒜.LocalFamily ℝ} (hf : ∀ b, 𝒜.IsContinuous (f b))
    (c : Fin k → ℝ) : G.integral (fun a x => ∑ b, c b * f b a x) = ∑ b, c b * G.integral (f b) := by
  have hm : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  rw [(hm G).integral_finset_sum Finset.univ (f := fun b a x => c b * f b a x) (fun b _ => isContinuous_const_mul (hf b) (c b))]
  simp only [(hm G).integral_const_mul]

theorem thickeningInner_sum_smul_right [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N k : ℕ} {ξ : ThickenedTargetSpace 𝒜 V N} (hξ : ξ.1 ∈ B.negativeActionCocycle.smoothSections) {χ : Fin k → ThickenedTargetSpace 𝒜 V N}
    (hχ : ∀ b, (χ b).1 ∈ B.negativeActionCocycle.smoothSections) (c : Fin k → ℝ) :
    ThickeningChoice.spinorParameterInner M ξ (∑ b, c b • χ b) = ∑ b, c b * ThickeningChoice.spinorParameterInner M ξ (χ b) := by
  unfold ThickeningChoice.spinorParameterInner
  have e1 : (fun a x => ⟪ξ.1 a x, (∑ b, c b • χ b).1 a x⟫) =
      fun a x => ∑ b, c b * ⟪ξ.1 a x, (χ b).1 a x⟫ := by
    funext a x; simp [fst_finset_sum, Finset.sum_apply, inner_sum, inner_smul_right]
  rw [e1, integral_sum_mul M.frameGeometry (fun b => isContinuous_inner_of_mem_smoothSections hP M.frameGeometry hξ (hχ b)) c]
  simp [snd_fst_finset_sum, snd_snd_finset_sum, inner_sum, inner_smul_right, mul_add, Finset.sum_add_distrib]

theorem integrable_inner_of_continuous_memLp {ψ φ : RealFourSpace → V} (hψ : Continuous ψ ∧ MemLp ψ 2) (hφ : Continuous φ ∧ MemLp φ 2) :
    Integrable fun z => ⟪ψ z, φ z⟫ := by
  refine Integrable.mono' (hψ.2.norm.integrable_mul hφ.2.norm) (hψ.1.inner hφ.1).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  exact norm_inner_le_norm _ _

abbrev ThickenedVertexSpace (𝒜 : FiniteAtlas X) (V : Type) (N n : ℕ) : Type := ThickenedTargetSpace 𝒜 V N × (Fin n → RealFourSpace → V)
def IsSmoothSquareIntegrable (B : LiftedPrincipalBundle P 𝒜) {N n : ℕ} (x : ThickenedVertexSpace 𝒜 V N n) : Prop :=
  x.1.1 ∈ B.negativeActionCocycle.smoothSections ∧ ∀ v, Continuous (x.2 v) ∧ MemLp (x.2 v) 2
def thickenedInner {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N n : ℕ} (x y : ThickenedVertexSpace 𝒜 V N n) : ℝ :=
  ThickeningChoice.spinorParameterInner M x.1 y.1 + ∑ v, ∫ z, ⟪x.2 v z, y.2 v z⟫

theorem thickenedInner_comm {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N n : ℕ} (x y : ThickenedVertexSpace 𝒜 V N n) : thickenedInner M x y = thickenedInner M y x := by
  simp only [thickenedInner, ThickeningChoice.spinorParameterInner, real_inner_comm]

theorem isSmoothSquareIntegrable_sum_smul {B : LiftedPrincipalBundle P 𝒜} {N n k : ℕ} {x : Fin k → ThickenedVertexSpace 𝒜 V N n} (hx : ∀ b, IsSmoothSquareIntegrable B (x b))
    (c : Fin k → ℝ) : IsSmoothSquareIntegrable B (∑ b, c b • x b) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [fst_finset_sum, Prod.smul_fst]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hx b).1
  · have e : (∑ b, c b • x b).2 v = fun z => ∑ b, c b • (x b).2 v z := by
      funext z; simp [Prod.snd_sum, Finset.sum_apply]
    rw [e]
    exact ⟨continuous_finsetSum _ fun b _ => ((hx b).2 v).1.const_smul _,
      memLp_finsetSum _ fun b _ => ((hx b).2 v).2.const_smul _⟩

theorem thickenedInner_sum_smul_right [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N n k : ℕ} {x : ThickenedVertexSpace 𝒜 V N n} (hx : IsSmoothSquareIntegrable B x) {y : Fin k → ThickenedVertexSpace 𝒜 V N n} (hy : ∀ b, IsSmoothSquareIntegrable B (y b))
    (c : Fin k → ℝ) : thickenedInner M x (∑ b, c b • y b) = ∑ b, c b * thickenedInner M x (y b) := by
  unfold thickenedInner
  rw [show (∑ b, c b • y b).1 = ∑ b, c b • (y b).1 by simp [fst_finset_sum],
    thickeningInner_sum_smul_right hP M hx.1 (fun b => (hy b).1) c]
  have e : ∀ v, ∫ z, ⟪x.2 v z, (∑ b, c b • y b).2 v z⟫ = ∑ b, c b * ∫ z, ⟪x.2 v z, (y b).2 v z⟫ := by
    intro v
    have : (fun z => ⟪x.2 v z, (∑ b, c b • y b).2 v z⟫) =
        fun z => ∑ b, c b * ⟪x.2 v z, (y b).2 v z⟫ := by
      funext z; simp [Prod.snd_sum, Finset.sum_apply, inner_sum, inner_smul_right]
    rw [this, integral_finsetSum _ fun b _ => (integrable_inner_of_continuous_memLp (hx.2 v) ((hy b).2 v)).const_mul _]
    simp only [integral_const_mul]
  simp only [e, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end

end FrameChangeLinearity
end MonopoleEquations
