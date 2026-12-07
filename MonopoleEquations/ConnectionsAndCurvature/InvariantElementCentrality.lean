import MonopoleEquations.ConnectionsAndCurvature.MomentMapNonvanishingHypotheses
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace InvariantElementCentrality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem factorNormSq_eq_zero {f : GaugeFactor r s} {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    (h : ∀ (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), α.factor = f → w a α = 0) : factorNormSq f w = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => ?_
  split_ifs with hα
  · rw [h a α hα, mul_zero]
  · rfl

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (b : Fin 3) :
    selfDualTensorMap 1 κ w b = κ (w b) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul, Finset.sum_ite_eq]

def spFactorSingle (f : Fin r) (p : ℍ) : GaugeAmbientAlgebra r s := (Function.update 1 f p, 1)

theorem spFactorSingle_mem_unitary {f : Fin r} {p : ℍ} (hp : ‖p‖ = 1) : spFactorSingle (s := s) f p ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => by simp [spFactorSingle]⟩
  by_cases h : a = f
  · subst h; simp [spFactorSingle, hp]
  · simp [spFactorSingle, h]

theorem sp_component_eq_zero_of_adjointAction_eq {f : Fin r} {ξ : InfinitesimalGaugeAlgebra r s} (h : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ)
    (m : Fin 3) : ξ (.inl (f, m)) = 0 := by
  have e : ∀ (g : GaugeAmbientAlgebra r s) (k : Fin 3), InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ →
      ∑ l, conjImMatrix (g.1 f) k l * ξ (.inl (f, l)) = ξ (.inl (f, k)) :=
    fun g k hg => by rw [← InfinitesimalGaugeAlgebra.adjointAction_inl, hg]
  have hi := h _ (spFactorSingle_mem_unitary (s := s) (f := f) (norm_imaginaryUnits 0))
  have hj := h _ (spFactorSingle_mem_unitary (s := s) (f := f) (norm_imaginaryUnits 1))
  have i1 := e _ 1 hi
  have i2 := e _ 2 hi
  have j0 := e _ 0 hj
  simp [spFactorSingle, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at i1 i2 j0
  fin_cases m <;> simp <;> linarith

end InvariantElementCentrality
open InvariantElementCentrality

theorem exists_momentMap_ne_zero_of_topologicalCharge_pos [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {η} {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary →
    M.IsSolution t η c → (∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η a x) = η a x) →
    ∀ f : Fin r, 0 < M.topologicalCharge (.inl f) c.potential →
    ∃ a, ∃ x ∈ 𝒜.chartTarget a, ∃ i m, P.momentMap (c.matterField a x) i (.inl (f, m)) ≠ 0 := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t η c hP hc hη f hlev
  by_contra hno
  push Not at hno
  have fMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have fE : IntegratedEnergyIdentities := @Fact.out IntegratedEnergyIdentities _
  have hMe : M.frameGeometry.IntegralProperties := fMe M.frameGeometry
  have hL := (fE M t hP).2.1 c.potential hc.isSmoothConfiguration.isConnection (.inl f)
  have izero : M.frameGeometry.integral (fun _ _ => (0 : ℝ)) = 0 := by simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  have hP0 : M.frameGeometry.integral (fun a x => factorNormSq (.inl f) (selfDualFieldStrength (M.frame a) (c.potential a) x)) = 0 := by
    rw [hMe.integral_congr (g := fun _ _ => (0 : ℝ)) (fun a x hx => by
      show factorNormSq (.inl f) (selfDualFieldStrength (M.frame a) (c.potential a) x) = 0
      refine factorNormSq_eq_zero fun b α hα => ?_
      rcases α with ⟨f', m⟩ | b'
      · have hf : f' = f := by simpa [GaugeAlgebraBasisIndex.factor] using hα
        subst hf
        have h1 := sub_eq_iff_eq_add.1 ((hc.isSolutionOn a).curvatureResidual_eq x hx)
        have hm := hno a x hx b m
        have hz := sp_component_eq_zero_of_adjointAction_eq (f := f') (ξ := η a x b) (fun g hg => by
          have := congrArg (fun w : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => w b) (hη a x g hg)
          simpa only [selfDualTensorMap_one_apply] using this) m
        rw [h1]
        show η a x b (.inl (f', m)) + InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap b (c.matterField a x) (c.matterField a x)) (.inl (f', m)) = 0
        rw [InfinitesimalGaugeAlgebra.couplingScale_apply, hz]
        have hm' : P.polarizedMomentMap b (c.matterField a x) (c.matterField a x) (.inl (f', m)) = 0 := hm
        rw [hm']; simp
      · simp [GaugeAlgebraBasisIndex.factor] at hα), izero]
  have hMn : 0 ≤ M.frameGeometry.integral (fun a x => factorNormSq (.inl f) (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) :=
    hMe.integral_nonneg fun a x _ => factorNormSq_nonneg _ _
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  have := mul_pos hpi hlev
  linarith

namespace InvariantElementCentrality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem infinitesimalAction_comm_of_groupAction_comm {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {L : V →L[ℝ] V}
    (hL : ∀ g, L * P.groupAction g = P.groupAction g * L) (ξ : InfinitesimalGaugeAlgebra r s) : L * P.infinitesimalAction ξ = P.infinitesimalAction ξ * L := by
  have hD := QuaternionicActionDerivative.hasFDerivAt_groupAction hP 1
  have h1 : HasFDerivAt (fun g => L * P.groupAction g)
      ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) L) ∘L fderiv ℝ P.groupAction 1) 1 :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) L).hasFDerivAt.comp 1 hD
  have h2 : HasFDerivAt (fun g => P.groupAction g * L)
      (((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip L) ∘L fderiv ℝ P.groupAction 1) 1 :=
    ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip L).hasFDerivAt.comp 1 hD
  have e : (fun g => L * P.groupAction g) = fun g => P.groupAction g * L := funext hL
  rw [e] at h1
  have := congrArg (fun D : GaugeAmbientAlgebra r s →L[ℝ] (V →L[ℝ] V) => D (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction] using this

theorem apply_proj_eq_zero_of_irreducible {P : QuaternionicRepresentation r s V} {π T : V →L[ℝ] V}
    (hirr : ∀ N : Submodule ℝ V, (∀ v ∈ N, π v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) →
      N = ⊥ ∨ ∀ v, π v ∈ N)
    (hidem : π * π = π) (hπq : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π) (hπr : ∀ ξ, π * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π)
    (hTq : ∀ a, T * P.quaternionMul a = P.quaternionMul a * T) (hTr : ∀ ξ, T * P.infinitesimalAction ξ = P.infinitesimalAction ξ * T)
    {w : V} (hw : π w ≠ 0) (hTw : T (π w) = 0) (v : V) : T (π v) = 0 := by
  let N : Submodule ℝ V :=
    LinearMap.ker (T : V →ₗ[ℝ] V) ⊓ LinearMap.ker ((π - 1 : V →L[ℝ] V) : V →ₗ[ℝ] V)
  have mem : ∀ u, u ∈ N ↔ T u = 0 ∧ π u = u := by
    intro u; simp [N, sub_eq_zero]
  have hinv : ∀ u ∈ N, π u = u ∧ (∀ a, P.quaternionMul a u ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ u ∈ N := by
    intro u hu
    rw [mem] at hu
    refine ⟨hu.2, fun a => (mem _).2 ⟨?_, ?_⟩, fun ξ => (mem _).2 ⟨?_, ?_⟩⟩
    · have := DFunLike.congr_fun (hTq a) u
      simp only [ContinuousLinearMap.mul_apply] at this; rw [this, hu.1, map_zero]
    · have := DFunLike.congr_fun (hπq a) u
      simp only [ContinuousLinearMap.mul_apply] at this; rw [this, hu.2]
    · have := DFunLike.congr_fun (hTr ξ) u
      simp only [ContinuousLinearMap.mul_apply] at this; rw [this, hu.1, map_zero]
    · have := DFunLike.congr_fun (hπr ξ) u
      simp only [ContinuousLinearMap.mul_apply] at this; rw [this, hu.2]
  rcases hirr N hinv with h | h
  · exfalso; apply hw
    have hpw : π (π w) = π w := by
      have := DFunLike.congr_fun hidem w; simpa using this
    have : π w ∈ N := (mem _).2 ⟨hTw, hpw⟩
    rw [h] at this; simpa using this
  · exact ((mem _).1 (h v)).1

theorem eq_zero_of_forall_apply_proj_eq_zero {n : ℕ} {π : Fin n → V →L[ℝ] V} (hsum : ∑ β, π β = 1) (T : V →L[ℝ] V)
    (h : ∀ β w, T (π β w) = 0) : T = 0 := by
  ext w
  have : T w = T ((∑ β, π β) w) := by rw [hsum]; rfl
  rw [this, ContinuousLinearMap.sum_apply, map_sum]
  simp [h]

theorem mul_comm_of_forall_eq_one_or_eq_neg_one {z : GaugeAmbientAlgebra r s} (hz : ∀ f, z.1 f = 1 ∨ z.1 f = -1) (k : GaugeAmbientAlgebra r s) :
    z * k = k * z := by
  refine Prod.ext (funext fun f => ?_) (funext fun b => mul_comm _ _)
  rcases hz f with h | h <;> simp [h]

theorem toGaugeAlgebra_mul_comm_of_sp_eq_zero {ξ : InfinitesimalGaugeAlgebra r s} (hξ : ∀ f m, ξ (.inl (f, m)) = 0) (k : GaugeAmbientAlgebra r s) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * k = k * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  have h1 : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 = 0 := by
    funext a; rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst]; ext <;> simp [hξ]
  refine Prod.ext (funext fun f => ?_) (funext fun b => mul_comm _ _)
  simp [h1]

end InvariantElementCentrality
open InvariantElementCentrality

theorem central_trivial_of_fixes_irreducible_blocks : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {n : ℕ} {π : Fin n → V →L[ℝ] V} {v : Fin n → V},
    P.IsQuaternionicUnitary → (∀ β g, π β * P.groupAction g = P.groupAction g * π β) → (∀ β, π β * π β = π β) → ∑ β, π β = 1 →
    (∀ β (N : Submodule ℝ V), (∀ v ∈ N, π β v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) →
      N = ⊥ ∨ ∀ v, π β v ∈ N) → (∀ β a, π β * P.quaternionMul a = P.quaternionMul a * π β) → (∀ β, π β (v β) ≠ 0) →
    (∀ z ∈ unitary (GaugeAmbientAlgebra r s), (∀ f, z.1 f = 1 ∨ z.1 f = -1) → (∀ β, P.groupAction z (v β) = v β) →
      P.IsIneffectiveCentral (1, 1, z)) ∧
    ({g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite → ∀ ξ : InfinitesimalGaugeAlgebra r s, (∀ f m, ξ (.inl (f, m)) = 0) →
      (∀ β, P.infinitesimalAction ξ (v β) = 0) → ξ = 0) := by
  intro r s V _ _ _ P n π v hP hcomm hidem hsum hirr hπq hv
  have hπr : ∀ β ξ, π β * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π β := fun β => infinitesimalAction_comm_of_groupAction_comm hP (hcomm β)
  constructor
  · intro z hz hz1 hzv
    have hc := mul_comm_of_forall_eq_one_or_eq_neg_one hz1
    have hAd : ∀ η, InfinitesimalGaugeAlgebra.adjointAction z η = η := fun η => InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective (by
      rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hc (InfinitesimalGaugeAlgebra.toGaugeAlgebra η), mul_assoc, Unitary.mul_star_self_of_mem hz, mul_one])
    have hT : P.groupAction z - 1 = 0 := eq_zero_of_forall_apply_proj_eq_zero hsum _ fun β => apply_proj_eq_zero_of_irreducible (hirr β) (hidem β) (hπq β)
      (hπr β) (fun a => by rw [sub_mul, mul_sub, hP.groupAction_commute_quaternionMul, one_mul, mul_one])
      (fun η => by rw [sub_mul, mul_sub, hP.groupAction_mul_infinitesimalAction hz η, hAd, one_mul, mul_one]) (hv β) (by
        have := DFunLike.congr_fun (hcomm β z) (v β)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [ContinuousLinearMap.sub_apply, ← this, hzv, ContinuousLinearMap.one_apply, sub_self])
    have hact : P.groupAction z = 1 := sub_eq_zero.1 hT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [Unitary.star_mul_self_of_mem hz, Unitary.mul_star_self_of_mem hz]
    · intro k
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hc]
    · refine ContinuousLinearMap.ext fun x => ?_
      ext m
      simp [leftRightMulCLM, leftRightMulMatrix_one, ite_smul, Finset.sum_ite_eq]
    · show P.quaternionMul 1 * P.groupAction z = 1
      rw [hP.quaternionMul_one, hact, one_mul]
    · show P.quaternionMul 1 * P.groupAction z = 1
      rw [hP.quaternionMul_one, hact, one_mul]
  · intro hfin ξ hξ0 hξv
    have hbr : ∀ η, InfinitesimalGaugeAlgebra.bracket ξ η = 0 := fun η => InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective (by
      rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, toGaugeAlgebra_mul_comm_of_sp_eq_zero hξ0, sub_self, map_zero])
    have hrho0 : P.infinitesimalAction ξ = 0 := eq_zero_of_forall_apply_proj_eq_zero hsum _ fun β => apply_proj_eq_zero_of_irreducible (hirr β) (hidem β) (hπq β)
      (hπr β) (fun a => hP.infinitesimalAction_mul_quaternionMul_comm ξ a)
      (fun η => by
        have := hP.infinitesimalAction_bracket ξ η
        rw [hbr, map_zero, eq_comm, sub_eq_zero] at this
        exact this) (hv β) (by
        have := DFunLike.congr_fun (hπr β ξ) (v β)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [← this, hξv, map_zero])
    have hact1 : ∀ τ : ℝ, P.groupAction (NormedSpace.exp (τ • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) = 1 := by
      intro τ
      have := hP.groupAction_exp (τ • ξ)
      rw [map_smul, map_smul, hrho0, smul_zero, NormedSpace.exp_zero] at this
      exact this
    have hmem : ∀ τ : ℝ, NormedSpace.exp (τ • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) ∈
        {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1} := fun τ => by
      refine ⟨?_, hact1 τ⟩
      have := exp_toGaugeAlgebra_mem_unitary (τ • ξ)
      rwa [map_smul] at this
    have : Finite {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1} := hfin.to_subtype
    have hcont : Continuous fun τ : ℝ => NormedSpace.exp (τ • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) :=
      continuous_iff_continuousAt.2 fun τ =>
        (hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) τ).continuousAt
    let F : ℝ → {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1} := fun τ => ⟨_, hmem τ⟩
    have hF : Continuous F := hcont.subtype_mk _
    have hconst : ∀ τ : ℝ, NormedSpace.exp (τ • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = 1 := fun τ => by
      have := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hF (x := τ) (y := 0))
      simpa [F] using this
    have hd := hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (0 : ℝ)
    rw [show (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) = fun _ => 1 from funext hconst] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (1 : GaugeAmbientAlgebra r s))
    simp at h0
    exact InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective (by rw [h0, map_zero])

theorem momentMapNeZeroAndCentralTrivial_of_integralProperties [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : MomentMapNeZeroAndCentralTrivial := ⟨exists_momentMap_ne_zero_of_topologicalCharge_pos, central_trivial_of_fixes_irreducible_blocks⟩

instance instFactMomentMapNeZeroAndCentralTrivial [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] : Fact MomentMapNeZeroAndCentralTrivial :=
  ⟨momentMapNeZeroAndCentralTrivial_of_integralProperties⟩

end MonopoleEquations
