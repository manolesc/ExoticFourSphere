import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpanningProjection

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem inner_orthogonalSum (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := rfl

theorem firstOrderOperator_congr_of_eventuallyEq (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') {f g : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : covariantFirstOrderOperator e Γ γ f x = covariantFirstOrderOperator e Γ γ g x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem deformationOperator_congr_of_eventuallyEq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : P.unperturbedDeformationOperator e A u x = P.unperturbedDeformationOperator e A u' x := by
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] (fun y => (u' y).fst) :=
    h.fun_comp (fun z => z.fst)
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] (fun y => (u' y).snd) :=
    h.fun_comp (fun z => z.snd)
  simp only [QuaternionicRepresentation.unperturbedDeformationOperator, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.codiffSelfDualAdjoint, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq _ _ _ h1, firstOrderOperator_congr_of_eventuallyEq _ _ _ h2]

theorem negDeformationOperator_congr_of_eventuallyEq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A u' x := by
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] (fun y => (u' y).fst) :=
    h.fun_comp (fun z => z.fst)
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] (fun y => (u' y).snd) :=
    h.fun_comp (fun z => z.snd)
  simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq _ _ _ h1, firstOrderOperator_congr_of_eventuallyEq _ _ _ h2]

theorem deformationOperator_eventuallyEq_of_eventuallyEq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : P.unperturbedDeformationOperator e A u =ᶠ[𝓝 x] P.unperturbedDeformationOperator e A u' :=
  h.eventually_nhds.mono fun _ hy => deformationOperator_congr_of_eventuallyEq P e A hy
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def pointwiseAdjoint : LinearBundleMap 𝒜 r s V → LinearBundleMap 𝒜 r s V
  | .smulByFunction f => .smulByFunction f
  | .imaginaryQuaternionMul ϖ => .imaginaryQuaternionMul (-ϖ)
  | .selfDualToScalar ϖ => .scalarToSelfDual ϖ
  | .scalarToSelfDual ϖ => .selfDualToScalar ϖ
  | .couplingScale c => .couplingScale c
  | .blockProjection π => .blockProjection π

theorem star_pureImaginary_eq_neg (x : Fin 3 → ℝ) : star (imaginaryQuaternion x) = imaginaryQuaternion (-x) := by
  ext <;> simp [imaginaryQuaternion]

theorem inner_scale_symm (c : GaugeFactor r s → ℝ) (ξ η : InfinitesimalGaugeAlgebra r s) :
    ⟪InfinitesimalGaugeAlgebra.couplingScale c ξ, η⟫ = ⟪ξ, InfinitesimalGaugeAlgebra.couplingScale c η⟫ := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  show ⟪c α.factor * ξ α, η α⟫ = ⟪ξ α, c α.factor * η α⟫
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem inner_apply_left_eq_pointwiseAdjoint (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (u v : DeformationDomainFiber r s V) : ⟪o.apply P a x u, v⟫ = ⟪u, (pointwiseAdjoint o).apply P a x v⟫ := by
  cases o with
  | smulByFunction f => simp only [pointwiseAdjoint, LinearBundleMap.apply, real_inner_smul_left, real_inner_smul_right]
  | imaginaryQuaternionMul ϖ =>
    simp only [pointwiseAdjoint, LinearBundleMap.apply, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left,
      inner_zero_right, add_zero]
    rw [hP.inner_quaternionMul_left, star_pureImaginary_eq_neg]
    rfl
  | selfDualToScalar ϖ =>
    simp only [pointwiseAdjoint, LinearBundleMap.apply, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left,
      inner_zero_right, add_zero, zero_add, sum_inner, real_inner_smul_left, PiLp.inner_apply,
      real_inner_smul_right, PiLp.smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
  | scalarToSelfDual ϖ =>
    simp only [pointwiseAdjoint, LinearBundleMap.apply, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left,
      inner_zero_right, add_zero, zero_add, inner_sum, real_inner_smul_left, PiLp.inner_apply,
      real_inner_smul_right, PiLp.smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
  | couplingScale c =>
    simp only [pointwiseAdjoint, LinearBundleMap.apply, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left,
      inner_zero_right, add_zero, zero_add, inner_scale_symm]
  | blockProjection π =>
    simp only [pointwiseAdjoint, LinearBundleMap.apply, inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_left,
      inner_zero_right, add_zero]
    exact ho.2.1 _ _

theorem inner_apply_right_eq_pointwiseAdjoint (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (u v : DeformationDomainFiber r s V) : ⟪u, o.apply P a x v⟫ = ⟪(pointwiseAdjoint o).apply P a x u, v⟫ := by
  rw [real_inner_comm, inner_apply_left_eq_pointwiseAdjoint hP o ho, real_inner_comm]

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem smoothSections_ext {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext; funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem cFun_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem pointwiseAdjoint_isAdmissible {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) :
    (pointwiseAdjoint o).IsAdmissible B := by
  cases o with
  | imaginaryQuaternionMul ϖ => exact (hCA G (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_neg ho
  | _ => exact ho

variable [MeasurableSpace X] [BorelSpace X]

theorem exists_orderZero_operator_with_adjoint (hD : BundleMapOrderZeroWithAdjoint) (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (σ : InnerProductScale κ.smoothSections) (hc : IsEquivalentToCoordinateNorm σ)
    (hl : ZerothInnerEqIntegral G σ) (L : 𝒜.LocalFamily (W →L[ℝ] W)) (hL : 𝒜.IsSmooth L)
    (hm : ∀ u, κ.IsSmoothSection u → κ.IsSmoothSection fun a x => L a x (u a x)) :
    ∃ K Ks : κ.smoothSections →ₗ[ℝ] κ.smoothSections, (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x)) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ⟪(Ks v).1 a x, w⟫ = ⟪v.1 a x, L a x w⟫) ∧
      σ.IsBoundedLinear σ 0 0 K ∧ σ.IsBoundedLinear σ 0 0 Ks ∧ ∀ u v, σ.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v) := by
  obtain ⟨K, Ks, h1, h2, h3⟩ := hD X 𝒜 G W W κ κ hκ hκ L hL hm
  have h := h3 σ σ hc hc hl hl
  exact ⟨K, Ks, h1, h2, h.bounded 0, h.adjoint_bounded 0, h.inner_apply_eq_inner_adjoint⟩

theorem inner_apply_comm_of_symmetric_of_smul_commute (hAt : AtlasPropertiesHold) (hMe : IntegralPropertiesHold) (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle)
    (σ : InnerProductScale κ.smoothSections) (hl : ZerothInnerEqIntegral G σ) (Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections)
    (hsy : ∀ u v, σ.innerForm 0 (Q u) v = σ.innerForm 0 u (Q v))
    (hmul : ∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ u ∈ κ.smoothSections,
      (fun a x => 𝒜.localize f a x • u a x) ∈ κ.smoothSections)
    (hf : ∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ u v : κ.smoothSections,
      (∀ a x, v.1 a x = 𝒜.localize f a x • u.1 a x) → ∀ a x, (Q v).1 a x = 𝒜.localize f a x • (Q u).1 a x)
    (s t : κ.smoothSections) : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ⟪(Q s).1 a x, t.1 a x⟫ = ⟪s.1 a x, (Q t).1 a x⟫ := by
  intro a x hx
  have hA := hAt 𝒜
  have hM := hMe G
  have hC := hCA G κ κ
  set g : 𝒜.LocalFamily ℝ := fun a x => ⟪(Q s).1 a x, t.1 a x⟫ - ⟪s.1 a x, (Q t).1 a x⟫ with hg
  have i1 := hC.isSmooth_inner hκ (Q s).2.1 t.2.1
  have i2 := hC.isSmooth_inner hκ s.2.1 (Q t).2.1
  have gfun : 𝒜.IsCompatible g := fun a b x hx => by
    have h1 := i1.1.1 a b x hx
    have h2 := i2.1.1 a b x hx
    simp only at h1 h2
    simp only [hg]; rw [h1, h2]
  have gsm : 𝒜.IsSmooth g := fun a => (i1.2 a).sub (i2.2 a)
  have gcf : 𝒜.IsContinuous g := ⟨gfun, fun a => (gsm a).continuousOn⟩
  have hfs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (𝒜.globalize g) := hA.contMDiff_globalize gfun gsm
  have hfl : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize (𝒜.globalize g) a x = g a x := fun a x hx =>
    hA.globalize_chart_symm gfun a x hx
  let t' : κ.smoothSections := ⟨_, hmul _ hfs t.1 t.2⟩
  have hQt' := hf _ hfs t t' (fun a x => rfl)
  have e := hsy s t'
  rw [hl, hl] at e
  have e1 : G.integral (fun a x => ⟪(Q s).1 a x, t'.1 a x⟫) =
      G.integral (fun a x => g a x * ⟪(Q s).1 a x, t.1 a x⟫) := hM.integral_congr fun a x hx => by
    show ⟪(Q s).1 a x, 𝒜.localize (𝒜.globalize g) a x • t.1 a x⟫ = _
    rw [real_inner_smul_right, hfl a x hx]
  have e2 : G.integral (fun a x => ⟪s.1 a x, (Q t').1 a x⟫) =
      G.integral (fun a x => g a x * ⟪s.1 a x, (Q t).1 a x⟫) := hM.integral_congr fun a x hx => by
    show ⟪s.1 a x, (Q t').1 a x⟫ = _
    rw [hQt' a x, real_inner_smul_right, hfl a x hx]
  have e3 := hM.integral_sub (cFun_mul gcf i1.1) (cFun_mul gcf i2.1)
  have e4 : G.integral (fun a x => g a x * g a x) = 0 := by
    have : (fun a x => g a x * g a x) =
        fun a x => g a x * ⟪(Q s).1 a x, t.1 a x⟫ - g a x * ⟪s.1 a x, (Q t).1 a x⟫ := by
      funext a x; simp only [hg]; ring
    rw [this, e3, ← e1, ← e2, e, sub_self]
  have h0 := hM.eq_zero_of_integral_nonpos (cFun_mul gcf gcf) (fun a x _ => mul_self_nonneg _) e4.le a x hx
  have : g a x = 0 := mul_self_eq_zero.mp h0
  simpa [hg, sub_eq_zero] using this

end
end SpanningProjection
end MonopoleEquations
