import MonopoleEquations.BubblingCompactness.FieldStrengthGaugeCovariance
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformCovariance
variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}

theorem gaugeTransform_gaugeTransform_eqOn (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : IsSmoothUnitaryOn h U) :
    EqOn (gaugeTransform e h (gaugeTransform e g A)) (gaugeTransform e (fun x => h x * g x) A) U := by
  intro y hy
  have hU := he.isOpen
  ext1 i
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [toGaugeAlgebra_gaugeTransform hU hh hy, toGaugeAlgebra_gaugeTransform hU hg hy, toGaugeAlgebra_gaugeTransform hU (isSmoothUnitaryOn_mul hh hg) hy,
    directionalDeriv_mul (differentiableAt_of_contDiffOn_of_isOpen hU hh.contDiffOn hy) (differentiableAt_of_contDiffOn_of_isOpen hU hg.contDiffOn hy), star_mul]
  have hGG := Unitary.mul_star_self_of_mem (hg.mem_unitary y hy)
  rw [show e.directionalDeriv i h y * star (h y) = e.directionalDeriv i h y * (g y * star (g y)) * star (h y) by
    rw [hGG, mul_one]]
  noncomm_ring

theorem gaugeTransform_star_gaugeTransform_eqOn (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) :
    EqOn (gaugeTransform e (fun x => star (g x)) (gaugeTransform e g A)) A U := by
  intro y hy
  rw [gaugeTransform_gaugeTransform_eqOn he hg (isSmoothUnitaryOn_star hg) hy]
  ext1 i
  have h1 : e.directionalDeriv i (fun x => star (g x) * g x) y = 0 := by
    rw [directionalDeriv_congr_of_eqOn he.isOpen hy (g := fun _ => (1 : GaugeAmbientAlgebra r s))
      (fun z hz => Unitary.star_mul_self_of_mem (hg.mem_unitary z hz)) i]
    exact directionalDeriv_const _ i
  rw [gaugeTransform_apply, h1, zero_mul, map_zero, sub_zero, Unitary.star_mul_self_of_mem (hg.mem_unitary y hy),
    InfinitesimalGaugeAlgebra.adjointAction_one]
  rfl

def factorProj (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra r s := WithLp.toLp 2 fun α => if α.factor = f then ξ α else 0

theorem sum_sq_factor_eq_norm_factorProj_sq (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then ξ α ^ 2 else 0) = ‖factorProj f ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [factorProj, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  split_ifs <;> simp

theorem adjointAction_factorProj (G : GaugeAmbientAlgebra r s) (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction G (factorProj f ξ) = factorProj f (InfinitesimalGaugeAlgebra.adjointAction G ξ) := by
  ext (⟨a, k⟩ | b)
  · simp only [factorProj, PiLp.toLp_apply, InfinitesimalGaugeAlgebra.adjointAction_inl, GaugeAlgebraBasisIndex.factor, Sum.map_inl]
    by_cases h : (Sum.inl a : GaugeFactor r s) = f <;> simp [h]
  · simp only [factorProj, PiLp.toLp_apply, InfinitesimalGaugeAlgebra.adjointAction_inr, GaugeAlgebraBasisIndex.factor, Sum.map_inr, id]
    by_cases h : (Sum.inr b : GaugeFactor r s) = f <;> simp [h]

theorem sum_sq_factor_adjointAction_of_mem_unitary {G : GaugeAmbientAlgebra r s} (hG : G ∈ unitary (GaugeAmbientAlgebra r s)) (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then InfinitesimalGaugeAlgebra.adjointAction G ξ α ^ 2 else 0) =
      ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then ξ α ^ 2 else 0) := by
  rw [sum_sq_factor_eq_norm_factorProj_sq, sum_sq_factor_eq_norm_factorProj_sq, ← adjointAction_factorProj, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hG]

theorem sum_ite_factor_sq_sub (f : GaugeFactor r s) (P M : InfinitesimalGaugeAlgebra r s) :
    ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then P α ^ 2 - M α ^ 2 else 0) =
      (∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then P α ^ 2 else 0) -
        ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then M α ^ 2 else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

theorem selfDualPart_adjointAction (G : GaugeAmbientAlgebra r s) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction G (F i j))
    (a : Fin 3) : selfDualComponents _ F' a = InfinitesimalGaugeAlgebra.adjointAction G (selfDualComponents _ F a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, h]

theorem antiSelfDualPart_adjointAction (G : GaugeAmbientAlgebra r s) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction G (F i j))
    (a : Fin 3) : antiSelfDualComponents _ F' a = InfinitesimalGaugeAlgebra.adjointAction G (antiSelfDualComponents _ F a) := by
  fin_cases a <;> simp [antiSelfDualComponents, cotangentTensorEntry, h]

theorem topologicalChargeDensity_adjointAction_of_mem_unitary {G : GaugeAmbientAlgebra r s} (hG : G ∈ unitary (GaugeAmbientAlgebra r s)) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction G (F i j)) (f : GaugeFactor r s) : topologicalChargeDensity f F' = topologicalChargeDensity f F := by
  unfold topologicalChargeDensity
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_ite_factor_sq_sub f (selfDualComponents _ F' a) (antiSelfDualComponents _ F' a), sum_ite_factor_sq_sub f (selfDualComponents _ F a) (antiSelfDualComponents _ F a),
    selfDualPart_adjointAction G F F' h, antiSelfDualPart_adjointAction G F F' h, sum_sq_factor_adjointAction_of_mem_unitary hG, sum_sq_factor_adjointAction_of_mem_unitary hG]

end GaugeTransformCovariance

open GaugeTransformCovariance in
theorem gaugeCovariance_holds : CurvatureGaugeCovariant := by
  intro r s e U A g he hA hg
  refine ⟨contDiffOn_gaugeTransform he hA hg, fun x hx i j => fieldStrength_gaugeTransform he hA hg hx i j, fun x hx i => directionalDeriv_eq_sub_toGaugeAlgebra_gaugeTransform he.isOpen hg hx i,
    fun h hh => gaugeTransform_gaugeTransform_eqOn he hg hh, gaugeTransform_star_gaugeTransform_eqOn he hg, fun x hx ξ => InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hg.mem_unitary x hx) ξ,
    fun x hx f => topologicalChargeDensity_adjointAction_of_mem_unitary (hg.mem_unitary x hx) _ _ (fun i j => fieldStrength_gaugeTransform he hA hg hx i j) f,
    fun I u hu x hx => iteratedCovariantDerivAlong_adjointAction he hA hg u hu I x hx⟩

instance instFactGaugeCovariance : Fact CurvatureGaugeCovariant := ⟨gaugeCovariance_holds⟩

end MonopoleEquations
