import MonopoleEquations.LinearizationLimits.WordSpanProjectorFixesAdjoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockInclusions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def ActsOnBlockBy (π : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (p : V →L[ℝ] V) (t : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : Prop :=
  ∀ v, π a x (orthogonalSumMk (p v) 0) = t • (orthogonalSumMk (p v) 0 : DeformationDomainFiber r s V)

theorem isEquivariantProjection_apply_positiveAction {p : V →L[ℝ] V} (h : P.IsEquivariantProjection p) (k : SpinGaugeMonoid r s) (v : V) :
    p (P.positiveAction k v) = P.positiveAction k (p v) := by
  have := congrArg (fun T : V →L[ℝ] V => T v) (DeformationBlockInclusions.isEquivariantProjection_mul_positiveAction_comm h k)
  simpa [ContinuousLinearMap.mul_def] using this

theorem actsOnBlockBy_of_actsOnBlockBy_transition {B : LiftedPrincipalBundle P 𝒜} (hκP : B.positiveActionCocycle.IsOrthogonalCocycle) {p : V →L[ℝ] V} (hp : P.IsEquivariantProjection p)
    {π : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)}
    (hcoc : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.positiveFieldCocycle a b x = B.positiveFieldCocycle a b x ∘L π b (𝒜.transition a b x))
    {t : ℝ} (a b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (h : ActsOnBlockBy π p t b (𝒜.transition a b x)) :
    ActsOnBlockBy π p t a x := by
  intro v
  have hinj : Function.Injective (B.positiveActionCocycle a b x) := fun u w huw => by
    have := hκP.norm_apply_eq a b x hx (u - w)
    rw [map_sub, huw, sub_self, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  have hsurj : Function.Surjective (B.positiveActionCocycle a b x) :=
    (LinearMap.injective_iff_surjective (f := ((B.positiveActionCocycle a b x : V →L[ℝ] V) : V →ₗ[ℝ] V))).mp hinj
  obtain ⟨w, rfl⟩ := hsurj v
  have e1 : p (B.positiveActionCocycle a b x w) = B.positiveActionCocycle a b x (p w) := isEquivariantProjection_apply_positiveAction hp _ w
  have hc := congrArg (fun T => T (orthogonalSumMk (p w) 0)) (hcoc a b x hx)
  simp only [ContinuousLinearMap.comp_apply, positiveFieldCocycle_orthogonalSumMk_zero] at hc
  rw [e1, hc, h w, map_smul, positiveFieldCocycle_orthogonalSumMk_zero]

theorem actsOnBlockBy_chart_of_mem_source {B : LiftedPrincipalBundle P 𝒜} (hκP : B.positiveActionCocycle.IsOrthogonalCocycle) {p : V →L[ℝ] V} (hp : P.IsEquivariantProjection p)
    {π : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)}
    (hcoc : ∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.positiveFieldCocycle a b x = B.positiveFieldCocycle a b x ∘L π b (𝒜.transition a b x))
    {t : ℝ} (q : X) (a b : Fin 𝒜.numCharts) (ha : q ∈ (𝒜.chart a).source) (hb : q ∈ (𝒜.chart b).source)
    (h : ActsOnBlockBy π p t a (𝒜.chart a q)) : ActsOnBlockBy π p t b (𝒜.chart b q) := by
  have hx : 𝒜.chart b q ∈ 𝒜.overlap b a := ⟨(𝒜.chart b).map_source hb, by
    show (𝒜.chart b).symm (𝒜.chart b q) ∈ (𝒜.chart a).source
    rw [(𝒜.chart b).left_inv hb]; exact ha⟩
  refine actsOnBlockBy_of_actsOnBlockBy_transition hκP hp hcoc b a hx ?_
  have : 𝒜.transition b a (𝒜.chart b q) = 𝒜.chart a q := by
    show 𝒜.chart a ((𝒜.chart b).symm (𝒜.chart b q)) = 𝒜.chart a q
    rw [(𝒜.chart b).left_inv hb]
  rw [this]; exact h

theorem quaternionMul_eq_re_smul_add_imaginary (hP : P.IsQuaternionicUnitary) (q : ℍ) (w : V) :
    P.quaternionMul q w = q.re • w + P.quaternionMul (imaginaryQuaternion fun i => imCoords q i) w := by
  have e : q = q.re • (1 : ℍ) + imaginaryQuaternion fun i => imCoords q i := by
    ext <;> simp [imaginaryQuaternion, imCoords]
  conv_lhs => rw [e]
  rw [map_add, map_smul, hP.quaternionMul_one]
  rfl

theorem orthogonalSumMk_smul_add_zero {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] [NormedSpace ℝ W]
    [NormedSpace ℝ W'] (t : ℝ) (v w : W) : orthogonalSumMk (t • v + w) (0 : W') = t • orthogonalSumMk v 0 + orthogonalSumMk w 0 := by
  rw [smul_orthogonalSumMk, orthogonalSumMk_add_orthogonalSumMk, smul_zero, add_zero]

end DeformationBlockInclusions

open DeformationBlockInclusions in
theorem wordValuesSpanSections_of_fixesAdjoint [Fact WordSpanProjectorFixesAdjoint] [Fact ExistsWordSpanProjector] [Fact FunctionLinearEndomorphismIsBundleMap] [Fact HasAssociatedBundleCocycles] : WordValuesSpanSections := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hconn m c n β hm hc hβ hG y hy hperp
  obtain ⟨π, hπ⟩ := (Fact.out : ExistsWordSpanProjector) r s V X P 𝒜 B M hP m c hm hc
  have hAd := (Fact.out : WordSpanProjectorFixesAdjoint) r s V X P 𝒜 B M hP m c π n β hc hβ hG hπ
  obtain ⟨hBd⟩ := (inferInstance : Fact HasAssociatedBundleCocycles)
  have hκP : B.positiveActionCocycle.IsOrthogonalCocycle := (hBd (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).positiveActionCocycle_isOrthogonalCocycle
  have hact : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ, π a x (orthogonalSumMk 0 (orthogonalSumMk ξ 0)) = orthogonalSumMk 0 (orthogonalSumMk ξ 0) :=
    fun a x hx ξ => (hAd a x hx).2 (orthogonalSumMk ξ 0)
  have hidem : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, π a x (π a x u) = π a x u := fun a x hx u => by
    have := congrArg (fun T : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V => T u) (hπ.mul_self_and_symmetric a x hx).1
    simpa using this
  have dich : ∀ j a, ∀ x ∈ 𝒜.chartTarget a, ActsOnBlockBy π (β j) 0 a x ∨ ActsOnBlockBy π (β j) 1 a x := by
    intro j a x hx
    let N : Submodule ℝ V := LinearMap.ker ((β j - 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ⊓
      LinearMap.ker (((π a x - 1) ∘L (spinorInclusion : V →L[ℝ] DeformationDomainFiber r s V) : V →L[ℝ] DeformationDomainFiber r s V) : V →ₗ[ℝ] DeformationDomainFiber r s V)
    have hmem : ∀ v, v ∈ N ↔ β j v = v ∧ π a x (orthogonalSumMk v 0) = orthogonalSumMk v 0 := fun v => by
      simp [N, sub_eq_zero]
    have hinv : ∀ v ∈ N, β j v = v ∧ (∀ q, P.quaternionMul q v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := (hmem v).1 hv
      refine ⟨hv1, fun q => (hmem _).2 ⟨?_, ?_⟩, fun ξ => (hmem _).2 ⟨?_, ?_⟩⟩
      · have := congrArg (fun T : V →L[ℝ] V => T v) ((hβ.isEquivariantProjection j).2.2.1 q)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at this
        rw [this, hv1]
      · obtain ⟨ϖ, hϖ, hϖx⟩ := exists_isSmoothSection_eq_at B hP a x hx (WithLp.toLp 2 (imCoords q))
        have hcm := hπ.comm_op_apply (.imaginaryQuaternionMul ϖ) hϖ a x hx (orthogonalSumMk v 0)
        simp only [LinearBundleMap.apply, orthogonalSumMk_fst, hϖx, hv2] at hcm
        have e3 : (fun i => (WithLp.toLp 2 (imCoords q) : SelfDualTensor ℝ) i) = fun i => imCoords q i := by
          funext i; rfl
        rw [e3] at hcm
        rw [quaternionMul_eq_re_smul_add_imaginary hP q v, orthogonalSumMk_smul_add_zero, map_add, map_smul, hv2, hcm]
      · have := congrArg (fun T : V →L[ℝ] V => T v) (commute_rho_of_commute_groupAction hP (hβ.isEquivariantProjection j).2.2.2 ξ)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at this
        rw [this, hv1]
      · have h := hπ.apply_infinitesimalAction hact a x hx ξ (orthogonalSumMk v 0)
        simp only [orthogonalSumMk_fst, hv2] at h
        exact h
    rcases hβ.irreducible j N hinv with hN | hall
    · left
      intro v
      have hw1 : π a x (orthogonalSumMk (β j v) 0) = orthogonalSumMk (π a x (orthogonalSumMk (β j v) 0)).fst 0 := by
        have := (hAd a x hx).1 (orthogonalSumMk (β j v) 0)
        simpa using this
      have hb := hπ.comm_op_apply (.blockProjection (β j)) (hβ.isEquivariantProjection j) a x hx (orthogonalSumMk v 0)
      simp only [LinearBundleMap.apply, orthogonalSumMk_fst] at hb
      have hwN : (π a x (orthogonalSumMk (β j v) 0)).fst ∈ N := by
        refine (hmem _).2 ⟨?_, ?_⟩
        · rw [hb, orthogonalSumMk_fst]
          have := congrArg (fun T : V →L[ℝ] V => T (π a x (orthogonalSumMk v 0)).fst) (hβ.isEquivariantProjection j).1
          simpa [ContinuousLinearMap.mul_def] using this
        · rw [← hw1, hidem a x hx]
      rw [hN, Submodule.mem_bot] at hwN
      rw [hw1, hwN, zero_smul]; rfl
    · right
      intro v
      rw [one_smul]
      exact ((hmem _).1 (hall v)).2
  haveI := hconn
  have key : ∀ j a, ∀ x ∈ 𝒜.chartTarget a, ActsOnBlockBy π (β j) 1 a x := by
    intro j
    obtain ⟨a0, x0, hx0, hne⟩ := hG.exists_block_ne_zero j
    have disj : ∀ a x, ActsOnBlockBy π (β j) 0 a x → ActsOnBlockBy π (β j) 1 a x → False := fun a x h0 h1 => by
      have e := (h0 (c.matterField a0 x0)).symm.trans (h1 (c.matterField a0 x0))
      rw [zero_smul, one_smul] at e
      exact hne (congrArg (fun u : DeformationDomainFiber r s V => u.fst) e).symm
    let S : ℝ → Set X := fun t => {q | ∀ a, q ∈ (𝒜.chart a).source → ActsOnBlockBy π (β j) t a (𝒜.chart a q)}
    have hcoc := hπ.cocycle_comm
    have cover : ∀ q, q ∈ S 0 ∨ q ∈ S 1 := fun q => by
      have ha := (𝒜.exists_mem_chart_source q).choose_spec
      rcases dich j _ _ ((𝒜.chart _).map_source ha) with h | h
      · exact Or.inl fun b hb => actsOnBlockBy_chart_of_mem_source hκP (hβ.isEquivariantProjection j) hcoc q _ b ha hb h
      · exact Or.inr fun b hb => actsOnBlockBy_chart_of_mem_source hκP (hβ.isEquivariantProjection j) hcoc q _ b ha hb h
    have dsj : ∀ q, q ∈ S 0 → q ∈ S 1 → False := fun q h0 h1 => by
      have ha := (𝒜.exists_mem_chart_source q).choose_spec
      exact disj _ _ (h0 _ ha) (h1 _ ha)
    have closed : ∀ t, IsClosed (S t) := fun t => by
      refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun q hq => ?_)
      simp only [S, mem_compl_iff, mem_setOf_eq, not_forall] at hq
      obtain ⟨a, ha, hna⟩ := hq
      simp only [ActsOnBlockBy, not_forall] at hna
      obtain ⟨v, hv⟩ := hna
      have hcont : ContinuousOn (fun q => π a (𝒜.chart a q) (orthogonalSumMk (β j v) 0)) (𝒜.chart a).source :=
        (((hπ.isParallel a).contDiffOn.continuousOn).comp (𝒜.chart a).continuousOn (𝒜.chart a).mapsTo).clm_apply
          continuousOn_const
      refine ⟨(𝒜.chart a).source ∩ (fun q => π a (𝒜.chart a q) (orthogonalSumMk (β j v) 0)) ⁻¹'
        {z | z ≠ t • (orthogonalSumMk (β j v) 0 : DeformationDomainFiber r s V)}, fun q' hq' hS => hq'.2 (hS a hq'.1 v),
        hcont.isOpen_inter_preimage (𝒜.chart a).open_source isOpen_ne, ha, hv⟩
    have ne : (S 1).Nonempty := by
      have hfx := (hπ.apply_wordValue (.applyMap (.blockProjection (β j)) .field) ⟨hβ.isEquivariantProjection j, trivial⟩ a0 x0 hx0).2
      change π a0 x0 (orthogonalSumMk (β j (c.matterField a0 x0)) 0) = orthogonalSumMk (β j (c.matterField a0 x0)) 0 at hfx
      have h1 : ActsOnBlockBy π (β j) 1 a0 x0 := by
        rcases dich j a0 x0 hx0 with h | h
        · exfalso
          have e := (h (c.matterField a0 x0)).symm.trans hfx
          rw [zero_smul] at e
          exact hne (congrArg (fun u : DeformationDomainFiber r s V => u.fst) e).symm
        · exact h
      refine ⟨(𝒜.chart a0).symm x0, fun b hb => ?_⟩
      have hs := (𝒜.chart a0).map_target hx0
      refine actsOnBlockBy_chart_of_mem_source hκP (hβ.isEquivariantProjection j) hcoc _ a0 b hs hb ?_
      rw [(𝒜.chart a0).right_inv hx0]; exact h1
    have hS1 : S 1 = (S 0)ᶜ := by
      ext q
      exact ⟨fun h1 h0 => dsj q h0 h1, fun h0 => (cover q).resolve_left h0⟩
    have hcl : IsClopen (S 1) := ⟨closed 1, by rw [hS1]; exact (closed 0).isOpen_compl⟩
    have huniv := (isClopen_iff.mp hcl).resolve_left ne.ne_empty
    intro a x hx
    have hq : (𝒜.chart a).symm x ∈ S 1 := by rw [huniv]; trivial
    have := hq a ((𝒜.chart a).map_target hx)
    rwa [(𝒜.chart a).right_inv hx] at this
  have hV : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, π a x (orthogonalSumMk v 0) = orthogonalSumMk v 0 := by
    intro a x hx v
    have e : v = ∑ j, β j v := by rw [← ContinuousLinearMap.sum_apply, hβ.sum_eq_one]; rfl
    rw [← spinorInclusion_apply, e, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := key j a x hx v
    rw [one_smul] at this
    simpa using this
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have h0 := hπ.eq_zero_of_orthogonal y hy hperp a x hx
    have hid : π a x (y a x) = y a x := by
      have e : y a x = orthogonalSumMk (y a x).fst 0 + orthogonalSumMk 0 (y a x).snd := by
        rw [orthogonalSumMk_add_orthogonalSumMk, add_zero, zero_add, orthogonalSumMk_fst_snd]
      rw [e, map_add, hV a x hx, (hAd a x hx).2]
    rw [← hid, h0]; rfl
  · exact hy.2 a x hx

instance instFactWordSpan
    [Fact WordSpanProjectorFixesAdjoint] [Fact ExistsWordSpanProjector] [Fact FunctionLinearEndomorphismIsBundleMap] [Fact HasAssociatedBundleCocycles] : Fact WordValuesSpanSections := ⟨wordValuesSpanSections_of_fixesAdjoint⟩

end MonopoleEquations
