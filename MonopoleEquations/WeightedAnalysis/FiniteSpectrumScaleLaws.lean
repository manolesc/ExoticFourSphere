import MonopoleEquations.WeightedAnalysis.InnerProductSpaceScale
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FiniteDimensionalScale
open InnerProductScale

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem levelNorm_eq_norm_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k u = ‖σ.toCompletedLevel k u‖ :=
  ((hE S σ S σ k k).1 u).symm

theorem isBoundedBilinear_ofInnerProductSpace (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (i j k : ℕ) (Q : Z →ₗ[ℝ] S →ₗ[ℝ] S')
    (h : ∀ z, σ.IsBoundedLinear σ' j k (Q z)) : (InnerProductScale.ofInnerProductSpace Z).IsBoundedBilinear σ σ' i j k Q := by
  choose C hC using h
  set b := stdOrthonormalBasis ℝ Z
  refine ⟨∑ l, max (C (b l)) 0, fun u v => ?_⟩
  have hQ : Q u v = ∑ l, ⟪b l, u⟫ • Q (b l) v := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hn : 0 ≤ σ.levelNorm j v := Real.sqrt_nonneg _
  rw [levelNorm_ofInnerProductSpace, levelNorm_eq_norm_toCompletedLevel hE, hQ, map_sum]
  calc ‖∑ l, σ'.toCompletedLevel k (⟪b l, u⟫ • Q (b l) v)‖ ≤ ∑ l, ‖σ'.toCompletedLevel k (⟪b l, u⟫ • Q (b l) v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l, ‖u‖ * (max (C (b l)) 0 * σ.levelNorm j v) := Finset.sum_le_sum fun l _ => ?_
    _ = (∑ l, max (C (b l)) 0) * ‖u‖ * σ.levelNorm j v := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
  rw [map_smul, norm_smul, Real.norm_eq_abs, ← levelNorm_eq_norm_toCompletedLevel hE]
  have h1 : |⟪b l, u⟫| ≤ ‖u‖ := by
    have := abs_real_inner_le_norm (b l) u
    rwa [b.orthonormal.1 l, one_mul] at this
  have h2 : σ'.levelNorm k (Q (b l) v) ≤ max (C (b l)) 0 * σ.levelNorm j v :=
    (hC (b l) v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)

theorem continuousExtension_ofInnerProductSpace_eq_extensionOfLinearMap (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (j k : ℕ) (N : ℝ → Z →ₗ[ℝ] S) :
    (fun t => (InnerProductScale.ofInnerProductSpace Z).continuousExtension σ j k (N t)) = fun t => extensionOfLinearMap σ j k (N t) :=
  funext fun t => (isBoundedLinear_and_continuousExtension_eq hE σ j k (N t)).2

end FiniteDimensionalScale
open InnerProductScale FiniteDimensionalScale

theorem innerProductSpaceScaleLaws_of_continuousExtensionProperties [Fact ContinuousExtensionProperties] : InnerProductSpaceScaleLaws := by
  have hE : ContinuousExtensionProperties := Fact.out
  intro Z _ _ _
  refine ⟨isAdmissible_ofInnerProductSpace, levelNorm_ofInnerProductSpace, fun S _ _ σ => ⟨fun N j k => (isBoundedLinear_and_continuousExtension_eq hE σ j k N).1, fun N hN => ⟨fun k =>
    ⟨fun t => (isBoundedLinear_and_continuousExtension_eq hE σ k k (N t)).1, ?_⟩, fun k => ⟨fun t => (isBoundedLinear_and_continuousExtension_eq hE σ (k + 1) k (N t)).1, ?_⟩⟩,
    fun S' _ _ σ' Q => ⟨fun i j k h => isBoundedBilinear_ofInnerProductSpace hE σ σ' i j k Q h, fun h m j _ hj =>
      ⟨isBoundedBilinear_ofInnerProductSpace hE σ σ' m j j Q fun z => h z j, isBoundedBilinear_ofInnerProductSpace hE σ σ' j m j Q fun z => ?_⟩⟩⟩⟩
  · rw [continuousExtension_ofInnerProductSpace_eq_extensionOfLinearMap hE]
    exact contDiff_extensionOfLinearMap σ k k N fun z => hN z k
  · rw [continuousExtension_ofInnerProductSpace_eq_extensionOfLinearMap hE]
    exact contDiff_extensionOfLinearMap σ (k + 1) k N fun z => hN z k
  · obtain ⟨C, hC⟩ := h z m
    exact ⟨C, fun v => ((hE S' σ' S' σ' m j).2.2.2.2.1 _ hj).trans (hC v)⟩

instance instFactFiniteSpectrum [Fact ContinuousExtensionProperties] : Fact InnerProductSpaceScaleLaws := ⟨innerProductSpaceScaleLaws_of_continuousExtensionProperties⟩

end MonopoleEquations
