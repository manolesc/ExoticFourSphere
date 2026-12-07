import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SecondOrderEllipticRegularity

section
variable (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
def adjointCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun L M => map_add _ L M
      map_smul' := fun c L => by simp }
variable {W W'}
theorem realAdjoint_inner_left (L : W →L[ℝ] W') (y : W') (v : W) : ⟪adjointCLM W W' L y, v⟫ = ⟪y, L v⟫ :=
  ContinuousLinearMap.adjoint_inner_left L v y
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem eq_zero_of_integral_inner_eq_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜)
    (g : 𝒜.LocalFamily W) (hg : 𝒜.IsSmooth g)
    (H : ∀ ξ : κ.smoothSections, ∃ h : 𝒜.LocalFamily ℝ, 𝒜.IsContinuous h ∧ G.integral h = 0 ∧
      ∀ b, ∀ z ∈ 𝒜.chartTarget b, h b z = ⟪g b z, ξ.1 b z⟫) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, g a x = 0 := by
  intro a x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (𝒜.chart a).open_target x0 hx0
  let bump : ContDiffBump x0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set χ : RealFourSpace → ℝ := ⇑bump with hχ
  let u : RealFourSpace → W := fun x => χ x • g a x
  have hu : ContDiffOn ℝ ∞ u (𝒜.chartTarget a) := bump.contDiff.contDiffOn.smul (hg a)
  set K := Metric.closedBall x0 (ε / 2) with hKdef
  have hK : IsCompact K := isCompact_closedBall x0 _
  have hKU : K ⊆ 𝒜.chartTarget a := fun x hx =>
    hball (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by linarith)))
  have hzero : ∀ x ∈ 𝒜.chartTarget a, x ∉ K → u x = 0 := by
    intro x _ hxK
    have : x ∉ Function.support χ := by
      rw [hχ, bump.support_eq]; exact fun h => hxK (Metric.ball_subset_closedBall h)
    simp [u, Function.notMem_support.1 this]
  have hsecCalc := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ
  obtain ⟨s, hs, hsa, hs0⟩ := hsecCalc.exists_isSmoothSection_extend_zero hκ a hu hK hKU hzero
  obtain ⟨ξ, hξ⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W κ hκ).2.1 s hs
  have MA := (Fact.out (p := IntegralPropertiesHold)) G
  obtain ⟨h, hcf, hint, heq⟩ := H ξ
  have key : ∀ x ∈ 𝒜.chartTarget a, h a x = χ x * ‖g a x‖ ^ 2 := by
    intro x hx
    rw [heq a x hx, hξ a hx, hsa hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have nonneg : ∀ b, ∀ z ∈ 𝒜.chartTarget b, 0 ≤ h b z := by
    intro b z hzU
    by_cases hz : (𝒜.chart b).symm z ∈ (𝒜.chart a).symm '' K
    · obtain ⟨x, hxK, hxe⟩ := hz
      have hxU := hKU hxK
      have hzov : z ∈ 𝒜.overlap b a := ⟨hzU, by
        show (𝒜.chart b).symm z ∈ (𝒜.chart a).source
        rw [← hxe]; exact (𝒜.chart a).map_target hxU⟩
      have hψ : 𝒜.transition b a z = x := by
        show 𝒜.chart a ((𝒜.chart b).symm z) = x
        rw [← hxe]; exact (𝒜.chart a).right_inv hxU
      rw [hcf.1 b a z hzov, hψ, key x hxU]
      exact mul_nonneg (bump.nonneg) (by positivity)
    · rw [heq b z hzU, hξ b hzU, hs0 b z hzU hz, inner_zero_right]
  have h0 := MA.eq_zero_of_integral_nonpos hcf nonneg (le_of_eq hint) a x0 hx0
  rw [key x0 hx0, show χ x0 = 1 from bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))] at h0
  simpa using h0

theorem orderZero_of_l2Adjoint_orderZero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact LocalOperatorsExist] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle)
    (hκ' : κ'.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) (τ : InnerProductScale κ.smoothSections) (τ' : InnerProductScale κ'.smoothSections) (hτ : ZerothInnerEqIntegral G τ)
    (hτ' : ZerothInnerEqIntegral G τ') (S : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (R : κ'.smoothSections →ₗ[ℝ] κ.smoothSections) (hS : IsZerothOrderDiffOp S)
    (h : ∀ ξ y, τ'.innerForm 0 (S ξ) y = τ.innerForm 0 ξ (R y)) : IsZerothOrderDiffOp R := by
  obtain ⟨B, hB, hSB⟩ := hS
  refine ⟨fun a x => adjointCLM W W' (B a x), fun a => (adjointCLM W W').contDiff.comp_contDiffOn (hB a), ?_⟩
  intro y a x hx
  have A1 := (Fact.out (p := HasSmoothSectionCalculus)) G κ κ
  have A2 := (Fact.out (p := HasSmoothSectionCalculus)) G κ' κ'
  have MA := (Fact.out (p := IntegralPropertiesHold)) G
  have hz := eq_zero_of_integral_inner_eq_zero hκ G (fun b z => adjointCLM W W' (B b z) (y.1 b z) - (R y).1 b z) ?sm ?H a x hx
  · exact (sub_eq_zero.1 hz).symm
  · intro b
    exact (((adjointCLM W W').contDiff.comp_contDiffOn (hB b)).clm_apply (y.2.1.1 b)).sub ((R y).2.1.1 b)
  · intro ξ
    have c1 := (A2.isSmooth_inner hκ' y.2.1 (S ξ).2.1).1
    have c2 := (A1.isSmooth_inner hκ (R y).2.1 ξ.2.1).1
    refine ⟨fun b z => ⟪y.1 b z, (S ξ).1 b z⟫ - ⟪(R y).1 b z, ξ.1 b z⟫, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b c z hz; exact congrArg₂ (· - ·) (c1.1 b c z hz) (c2.1 b c z hz)
    · intro b; exact (c1.2 b).sub (c2.2 b)
    · rw [MA.integral_sub c1 c2]
      have e1 : G.integral (fun b z => ⟪y.1 b z, (S ξ).1 b z⟫) = τ'.innerForm 0 (S ξ) y := by
        rw [hτ']; congr 1; funext b z; exact real_inner_comm _ _
      have e2 : G.integral (fun b z => ⟪(R y).1 b z, ξ.1 b z⟫) = τ.innerForm 0 ξ (R y) := by
        rw [hτ]; congr 1; funext b z; exact real_inner_comm _ _
      rw [e1, e2, h, sub_self]
    · intro b z hz
      simp only [inner_sub_left, hSB ξ b z hz, realAdjoint_inner_left]

end SecondOrderEllipticRegularity
end MonopoleEquations
