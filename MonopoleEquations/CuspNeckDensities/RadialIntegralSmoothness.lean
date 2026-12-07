import MonopoleEquations.CuspNeckDensities.ParametricIntervalIntegralSmoothness
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts

section
variable {X Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem continuousOn_iteratedFDeriv {F : X → V} {O : Set X} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j F) O := by
  have h := hF.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hO.uniqueDiffOn
  exact h.congr fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm

theorem norm_iteratedFDeriv_comp_affine_le {F : X → V} {O : Set X} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (c : X) (L : Z →L[ℝ] X) (hL : ‖L‖ ≤ 1) {z : Z} (hz : c + L z ∈ O) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => F (c + L z)) z‖ ≤ ‖iteratedFDeriv ℝ j F (c + L z)‖ := by
  set G : X → V := fun w => F (c + w) with hG
  set O' : Set X := (fun w => c + w) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (by fun_prop)
  have hGs : ContDiffOn ℝ ∞ G O' := hF.comp (by fun_prop : ContDiff ℝ ∞ fun w : X => c + w).contDiffOn
    (fun w hw => hw)
  have hLo : IsOpen (L ⁻¹' O') := hO'o.preimage L.continuous
  have hzL : L z ∈ O' := hz
  have e1 := L.iteratedFDerivWithin_comp_right hGs hO'o.uniqueDiffOn hLo.uniqueDiffOn hzL
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hLo hzL, iteratedFDerivWithin_of_isOpen j hO'o hzL] at e1
  have e2 : (fun z => F (c + L z)) = G ∘ L := rfl
  rw [e2, e1]
  have e3 : iteratedFDeriv ℝ j G (L z) = iteratedFDeriv ℝ j F (c + L z) := by
    rw [hG]; exact iteratedFDeriv_comp_add_left j c (L z)
  rw [e3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _i : Fin j, ‖L‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  nlinarith [norm_nonneg (iteratedFDeriv ℝ j F (c + L z))]

theorem isSmoothNear_comp_affine {F : X → V} {O : Set X} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (c : X) (L : Z →L[ℝ] X) {z : Z} (hz : c + L z ∈ O) : IsSmoothNear (fun z => F (c + L z)) z := by
  have hc : Continuous fun z => c + L z := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hz)] with z' hz'
  exact (hF.contDiffAt (hO.mem_nhds hz')).comp z' (by fun_prop)

theorem exists_jetBoundedOn_comp_affine {F : X → V} {O K : Set X} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hF : ContDiffOn ℝ ∞ F O) : ∃ C, 0 ≤ C ∧ ∀ (c : X) (L : Z →L[ℝ] X), ‖L‖ ≤ 1 → ∀ S : Set Z,
      (∀ z ∈ S, c + L z ∈ K) → JetBoundedOn 15 C S (fun z => F (c + L z)) := by
  have hb : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ Cj := by
    intro j
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_iteratedFDeriv hO hF j).mono hKO)
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose Cf hCf0 hCf using hb
  refine ⟨∑ j ∈ Finset.range 16, Cf j, Finset.sum_nonneg fun j _ => hCf0 j, ?_⟩
  intro c L hL S hS z hz
  refine ⟨isSmoothNear_comp_affine hO hF c L (hKO (hS z hz)), fun j hj => ?_⟩
  refine (norm_iteratedFDeriv_comp_affine_le hO hF c L hL (hKO (hS z hz)) j).trans ((hCf j _ (hS z hz)).trans ?_)
  exact Finset.single_le_sum (f := Cf) (fun i _ => hCf0 i) (Finset.mem_range.2 (by omega))
end

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem hasFDerivAt_radialIntegral_of_closed {Ω U : Set ℂ} {α : ℂ → ℂ →L[ℝ] W} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α Ω) (hsub : ∀ y ∈ U, ∀ t ∈ Icc (0:ℝ) 1, t • y ∈ Ω)
    (hsym : ∀ x ∈ Ω, ∀ v w, fderiv ℝ α x v w = fderiv ℝ α x w v) :
    ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, α (t • y) y) (α x) x := by
  intro x hx
  set F : ℝ × ℂ → W := fun p => α (p.1 • p.2) p.2 with hFdef
  set O : Set (ℝ × ℂ) := {p | p.1 • p.2 ∈ Ω} with hOdef
  have hOo : IsOpen O := hΩ.preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ F O :=
    (hα.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1 • p.2)).contDiffOn
      (fun p hp => hp)).clm_apply (by fun_prop)
  have hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩; exact hsub y hy t ht
  refine (hasFDerivAt_intervalIntegral_unit hOo hF hUO hx).congr_fderiv ?_
  have hdiff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ α (t • x) := fun t ht =>
    (hα.contDiffAt (hΩ.mem_nhds (hsub x hx t ht))).differentiableAt (by simp)
  have hpd : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, partialFderivSnd F (t, x) v =
      α (t • x) v + t • fderiv ℝ α (t • x) v x := by
    intro t ht v
    have h1 : HasFDerivAt (fun y : ℂ => t • y) (t • ContinuousLinearMap.id ℝ ℂ) x :=
      (hasFDerivAt_id x).const_smul t
    have h2 : HasFDerivAt (fun y => α (t • y) y)
        ((α (t • x)).comp (ContinuousLinearMap.id ℝ ℂ) +
          ((fderiv ℝ α (t • x)).comp (t • ContinuousLinearMap.id ℝ ℂ)).flip x) x :=
      ((hdiff t ht).hasFDerivAt.comp x h1).clm_apply (hasFDerivAt_id x)
    have := (hasFDerivAt_section_partialFderivSnd hOo hF (hUO ⟨ht, hx⟩)).unique h2
    rw [this]; simp
  have hcont : ContinuousOn (fun t : ℝ => partialFderivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_partialFderivSnd hOo hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hUO ⟨ht, hx⟩)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable_of_Icc zero_le_one)]
  have hft : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => s • α (s • x) v)
      (partialFderivSnd F (t, x) v) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hs : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h1 : HasDerivAt (fun s : ℝ => α (s • x) v) (fderiv ℝ α (t • x) x v) t := by
      have := ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp _ (hdiff t ht).hasFDerivAt
        ).comp_hasDerivAt t hs
      exact this
    have h2 : HasDerivAt (fun s : ℝ => s • α (s • x) v)
        (t • fderiv ℝ α (t • x) x v + (1 : ℝ) • α (t • x) v) t :=
      (hasDerivAt_id' t).smul h1
    convert h2 using 1
    rw [hpd t ht v, hsym _ (hsub x hx t ht)]
    simp [add_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hft
    ((ContinuousLinearMap.apply ℝ W v).continuous.comp_continuousOn hcont
      |>.intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem contDiffOn_and_hasFDerivAt_parametric_radialIntegral {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {β : Y × ℂ → ℂ →L[ℝ] W} {Ω U : Set (Y × ℂ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hβ : ContDiffOn ℝ ∞ β Ω) (hUΩ : ∀ p ∈ U, ∀ s ∈ Icc (0:ℝ) 1, (p.1, s • p.2) ∈ Ω)
    (hsym : ∀ p ∈ Ω, ∀ v w, fderiv ℝ (fun ξ => β (p.1, ξ)) p.2 v w =
      fderiv ℝ (fun ξ => β (p.1, ξ)) p.2 w v) :
    ContDiffOn ℝ ∞ (fun p : Y × ℂ => ∫ s in (0:ℝ)..1, β (p.1, s • p.2) p.2) U ∧
    ∀ p ∈ U, HasFDerivAt (fun ξ => ∫ s in (0:ℝ)..1, β (p.1, s • ξ) ξ) (β p) p.2 := by
  constructor
  · set F : ℝ × (Y × ℂ) → W := fun q => β (q.2.1, q.1 • q.2.2) q.2.2
    set O : Set (ℝ × (Y × ℂ)) := {q | (q.2.1, q.1 • q.2.2) ∈ Ω}
    have hOo : IsOpen O := hΩ.preimage (by fun_prop)
    have hF : ContDiffOn ℝ ∞ F O :=
      (hβ.comp (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × (Y × ℂ) => (q.2.1, q.1 • q.2.2))).contDiffOn
        (fun p hp => hp)).clm_apply (by fun_prop)
    exact contDiffOn_intervalIntegral hOo hU hF (by rintro ⟨s, p⟩ ⟨hs, hp⟩; exact hUΩ p hp s hs)
  · intro p hp
    obtain ⟨y, x⟩ := p
    have hc : Continuous fun ξ : ℂ => (y, ξ) := by fun_prop
    refine hasFDerivAt_radialIntegral_of_closed (Ω := {ξ | (y, ξ) ∈ Ω}) (U := {ξ | (y, ξ) ∈ U}) (hΩ.preimage hc) (hU.preimage hc)
      (hβ.comp (by fun_prop : ContDiff ℝ ∞ fun ξ : ℂ => (y, ξ)).contDiffOn (fun ξ h => h)) (fun ξ hξ t ht => hUΩ _ hξ t ht) ?_ x hp
    intro ξ hξ v w
    exact hsym (y, ξ) hξ v w
end

end CompactRegionDiscCharts
end MonopoleEquations
