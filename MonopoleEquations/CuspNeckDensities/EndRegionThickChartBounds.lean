import MonopoleEquations.CuspNeckDensities.EndRegionDerivBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem jetBoundedOn_congr_eventuallyEq {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C : ℝ} {S : Set E} {g g' : E → A} (h : JetBoundedOn k C S g)
    (he : ∀ x ∈ S, g' =ᶠ[𝓝 x] g) : JetBoundedOn k C S g' := by
  intro x hx
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [(he x hx).eventually_nhds, (h x hx).1] with y hy hy'
    exact hy'.congr_of_eventuallyEq hy
  · rw [((he x hx).iteratedFDeriv ℝ j).eq_of_nhds]; exact (h x hx).2 j hj

theorem exists_jetBoundedOn_thickChart [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] (K : Set ((ℝ × ℝ) × ℂ))
    (F : (ℝ × ℝ) × ℂ → ℝ) (be' : ℂ → ℝ) (r CF A bb : ℝ) (hCF : 0 ≤ CF) (hA : 1 ≤ A)
    (hjet : ∀ q ∈ K, JetBoundedOn 15 CF ({q.1} ×ˢ ball 0 1) (fun p => (F (p.1, q.2 + r * p.2), be' (q.2 + r * p.2))))
    (hnn : ∀ q ∈ K, ∀ ξ ∈ ball (0 : ℂ) 1, 0 ≤ be' (q.2 + r * ξ))
    (hq : ∀ q ∈ K, 0 ≤ be' q.2 ∧ be' q.2 ≤ bb) :
    ∃ C, 1 ≤ C ∧ ∀ q ∈ K,
      JetBoundedOn 15 C (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun p : ℝ × ℂ => F (q.1, q.2 + r * p.2) + 2 * Real.log r) ∧
      JetBoundedOn 15 C (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun p : ℝ × ℂ => be' (q.2 + r * p.2)) ∧
      JetBoundedOn 15 C (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun p : ℝ × ℂ => (((-(be' (q.2 + r * p.2)) / 2 : ℝ) : ℂ))) ∧
      JetBoundedOn 15 C (ball (0 : ℂ) 1) (fun ξ => Real.log (A + be' (q.2 + r * ξ)) - Real.log (A + be' q.2)) := by
  let ι := {q // q ∈ K}
  let S0 : ι → Set (ℝ × ℂ) := fun _ => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1
  have h1 : HasUniformDerivBounds 15 (fun i : ι => {i.1.1} ×ˢ ball (0 : ℂ) 1) 1
      (fun i p => (F (p.1, i.1.2 + r * p.2), be' (i.1.2 + r * p.2))) := hasUniformDerivBounds_of_jetBoundedOn (fun i => hjet i.1 i.2) hCF
  let Lk : ℝ × ℂ →L[ℝ] (ℝ × ℝ) × ℂ := (0 : ℝ × ℂ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hk : ∀ i : ι, (fun p : ℝ × ℂ => (i.1.1, p.2)) = fun p => (i.1.1, (0 : ℂ)) + Lk p := by
    intro i; funext p; ext <;> simp [Lk]
  have hkn : ‖Lk‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; show ‖((0 : ℝ × ℝ), p.2)‖ ≤ ‖p‖
    rw [Prod.norm_def, norm_zero]; exact max_le (norm_nonneg _) (norm_snd_le p)
  have hd : HasUniformDerivBounds 14 S0 1 (fun i : ι => fderiv ℝ (fun p : ℝ × ℂ => (i.1.1, p.2))) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_const 14 S0 (fun _ => Lk) 1 fun _ => hkn)
      (fun i x _ => Filter.Eventually.of_forall fun y => by
        rw [hk i]; exact (Lk.hasFDerivAt.const_add _).fderiv)
  have hm : ∀ i : ι, MapsTo (fun p : ℝ × ℂ => (i.1.1, p.2)) (S0 i) ({i.1.1} ×ˢ ball (0 : ℂ) 1) :=
    fun i (p : ℝ × ℂ) hp => ⟨rfl, hp.2⟩
  have hs : ∀ i : ι, ∀ x ∈ S0 i, IsSmoothNear (fun p : ℝ × ℂ => (i.1.1, p.2)) x := fun i x _ => by
    rw [hk i]; exact isSmoothNear_of_contDiff (contDiff_const.add Lk.contDiff) x
  have h2 := hasUniformDerivBounds_comp (k := 14) _ _ (fun (i : ι) (p : ℝ × ℂ) => (i.1.1, p.2)) h1 hm hs hd
  have hU := hasUniformDerivBounds_add (hasUniformDerivBounds_clm_apply h2 (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (hasUniformDerivBounds_const 15 S0 (fun _ => 2 * Real.log r) |2 * Real.log r| fun _ => le_of_eq (Real.norm_eq_abs _))
  obtain ⟨C1, hC1, hJ1⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hU
  obtain ⟨C2, hC2, hJ2⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_clm_apply h2 (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let Lph : ℝ × ℝ →L[ℝ] ℂ := (-(1 / 2 : ℝ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  obtain ⟨C3, hC3, hJ3⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_clm_apply h2 Lph)
  let Lk' : ℂ →L[ℝ] (ℝ × ℝ) × ℂ := (0 : ℂ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ ℂ)
  have hk' : ∀ i : ι, (fun ξ : ℂ => (i.1.1, ξ)) = fun ξ => (i.1.1, (0 : ℂ)) + Lk' ξ := by
    intro i; funext p; ext <;> simp [Lk']
  have hkn' : ‖Lk'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; show ‖((0 : ℝ × ℝ), p)‖ ≤ ‖p‖
    rw [Prod.norm_def, norm_zero]; exact max_le (norm_nonneg _) le_rfl
  let S1 : ι → Set ℂ := fun _ => ball (0 : ℂ) 1
  have hd' : HasUniformDerivBounds 14 S1 1 (fun i : ι => fderiv ℝ (fun ξ : ℂ => (i.1.1, ξ))) :=
    hasUniformDerivBounds_congr (hasUniformDerivBounds_const 14 S1 (fun _ => Lk') 1 fun _ => hkn')
      (fun i x _ => Filter.Eventually.of_forall fun y => by
        rw [hk' i]; exact (Lk'.hasFDerivAt.const_add _).fderiv)
  have hm' : ∀ i : ι, MapsTo (fun ξ : ℂ => (i.1.1, ξ)) (S1 i) ({i.1.1} ×ˢ ball (0 : ℂ) 1) :=
    fun i (p : ℂ) hp => ⟨rfl, hp⟩
  have hs' : ∀ i : ι, ∀ x ∈ S1 i, IsSmoothNear (fun ξ : ℂ => (i.1.1, ξ)) x := fun i x _ => by
    rw [hk' i]; exact isSmoothNear_of_contDiff (contDiff_const.add Lk'.contDiff) x
  have h3 := hasUniformDerivBounds_comp (k := 14) _ _ (fun (i : ι) (ξ : ℂ) => (i.1.1, ξ)) h1 hm' hs' hd'
  have h4 := hasUniformDerivBounds_add (hasUniformDerivBounds_const 15 S1 (fun _ => A) A fun _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]) (hasUniformDerivBounds_clm_apply h3 (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hUF := @Fact.out UniformDerivBoundsSpecialFunctions _
  unfold UniformDerivBoundsSpecialFunctions at hUF
  have h5 := ((@hUF ι ℂ _ _ 15 S1 1 1 one_pos).1 _ h4 (fun i x hx => by
    have := hnn i.1 i.2 x hx
    show 1 ≤ A + be' (i.1.2 + r * x); linarith)).1
  have h6 := hasUniformDerivBounds_add h5 (hasUniformDerivBounds_const 15 S1 (fun i => -Real.log (A + be' i.1.2)) (A + bb) fun i => by
    have h0 := hq i.1 i.2
    have hpos : 1 ≤ A + be' i.1.2 := by linarith
    have hl0 : 0 ≤ Real.log (A + be' i.1.2) := Real.log_nonneg hpos
    have hl1 : Real.log (A + be' i.1.2) ≤ A + be' i.1.2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hl0]; linarith)
  obtain ⟨C4, hC4, hJ4⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds h6
  refine ⟨max (max C1 C2) (max C3 C4), le_max_of_le_left (le_max_of_le_left hC1), fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact jetBoundedOn_mono (hJ1 ⟨q, hq⟩) (le_max_of_le_left (le_max_left _ _))
  · exact jetBoundedOn_mono (hJ2 ⟨q, hq⟩) (le_max_of_le_left (le_max_right _ _))
  · refine jetBoundedOn_congr_eventuallyEq (jetBoundedOn_mono (hJ3 ⟨q, hq⟩) (le_max_of_le_right (le_max_left _ _)))
      (fun x _ => Filter.Eventually.of_forall fun y => ?_)
    simp only [Lph, ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply]
    rw [Complex.real_smul]; push_cast; ring
  · refine jetBoundedOn_congr_eventuallyEq (jetBoundedOn_mono (hJ4 ⟨q, hq⟩) (le_max_of_le_right (le_max_right _ _)))
      (fun x _ => Filter.Eventually.of_forall fun y => ?_)
    simp only [sub_eq_add_neg]; rfl

end MonopoleEquations.EndRegionCharts
