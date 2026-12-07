import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DifferentialOperatorBounds

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem jetNormSq_congr_of_eqOn {U : Set RealFourSpace} {f g : RealFourSpace → A} (hU : IsOpen U) (h : Set.EqOn f g U) {x : RealFourSpace}
    (hx : x ∈ U) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]

theorem integralJetNormSq_congr_of_eqOn {K U : Set RealFourSpace} {f g : RealFourSpace → A} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (h : Set.EqOn f g U) (k : ℕ) : integralJetNormSq K k f = integralJetNormSq K k g :=
  setIntegral_congr_fun hK.measurableSet fun _ hx => jetNormSq_congr_of_eqOn hU h (hKU hx) k

theorem integralJetNormSq_le_mul_of_forall_le {K : Set RealFourSpace} {f : RealFourSpace → A} {g : RealFourSpace → A'} {C : ℝ} {j k : ℕ} (hK : IsCompact K)
    (hf : ContinuousOn (jetNormSq k f) K) (hg : ContinuousOn (jetNormSq j g) K)
    (h : ∀ x ∈ K, jetNormSq k f x ≤ C * jetNormSq j g x) : integralJetNormSq K k f ≤ C * integralJetNormSq K j g := by
  unfold integralJetNormSq
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hf.integrableOn_compact hK) ((hg.integrableOn_compact hK).const_mul C)
    hK.measurableSet h
end

theorem exists_sum_le_mul_sum_of_forall_le {ι S : Type} [Fintype ι] {p q : ι → S → ℝ} (hq : ∀ a u, 0 ≤ q a u)
    (h : ∀ a, ∃ C, ∀ u, p a u ≤ C * q a u) : ∃ C, 0 ≤ C ∧ ∀ u, ∑ a, p a u ≤ C * ∑ a, q a u := by
  choose c hc using h
  refine ⟨∑ a, |c a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (hc a u).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (hq a u)
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem levelInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u :=
  (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem isBoundedLinear_of_inner_self_le {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {j k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, σ'.innerForm k (P u) (P u) ≤ C * σ.innerForm j u u) : σ.IsBoundedLinear σ' j k P := by
  refine ⟨√C, fun u => ?_⟩
  unfold InnerProductScale.levelNorm
  rw [← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt (h u)

theorem exists_levelNorm_succ_le_of_inner_self_le {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, σ.innerForm (k + 1) u u ≤ C * (σ'.innerForm k (P u) (P u) + σ.innerForm k u u)) :
    ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u) := by
  refine ⟨√C, fun u => ?_⟩
  have ha := levelInner_self_nonneg σ' k (P u)
  have hb := levelInner_self_nonneg σ k u
  have hsum : √(σ'.innerForm k (P u) (P u) + σ.innerForm k u u) ≤ σ'.levelNorm k (P u) + σ.levelNorm k u := by
    unfold InnerProductScale.levelNorm
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (σ'.innerForm k (P u) (P u)),
      Real.sqrt_nonneg (σ.innerForm k u u),
      mul_nonneg (Real.sqrt_nonneg (σ'.innerForm k (P u) (P u))) (Real.sqrt_nonneg (σ.innerForm k u u))]
  calc σ.levelNorm (k + 1) u ≤ √(C * (σ'.innerForm k (P u) (P u) + σ.innerForm k u u)) := Real.sqrt_le_sqrt (h u)
    _ = √C * √(σ'.innerForm k (P u) (P u) + σ.innerForm k u u) := Real.sqrt_mul hC _
    _ ≤ √C * (σ'.levelNorm k (P u) + σ.levelNorm k u) := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
end

end DifferentialOperatorBounds
end MonopoleEquations
