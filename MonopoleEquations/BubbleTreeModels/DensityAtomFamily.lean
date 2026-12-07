import MonopoleEquations.BubbleTreeModels.DensityAtomScaleBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
open BubbleTreeContinuity
variable {ι : Type} {r s k : ℕ} {V : Type}

structure IsDensityAtomFamily (l : Filter ι) (n : ℕ) (N : ι → (RealFourSpace → ℝ) → ℝ) (f : ι → RealFourSpace → ℝ) (m : ι → Fin n → ℝ)
    (a : ι → Fin n → RealFourSpace) : Prop where
  eventually_eq_density_add_atoms : ∀ᶠ x in l, Continuous (f x) ∧ Integrable (f x) ∧ (∀ u, 0 ≤ f x u) ∧ (∀ c, 0 ≤ m x c) ∧
    ∀ φ, IsBoundedContinuous φ → N x φ = (∫ u, φ u * f x u) + ∑ c, m x c * φ (a x c)
  exists_totalMass_le : ∃ Mt, ∀ᶠ x in l, (∫ u, f x u) + ∑ c, m x c ≤ Mt
  atoms_uniformly_separated : ∃ sp > 0, ∀ᶠ x in l, ∀ c c', m x c ≠ 0 → m x c' ≠ 0 → a x c ≠ a x c' → sp ≤ dist (a x c) (a x c')
  atoms_bounded : ∃ R0, ∀ᶠ x in l, ∀ c, m x c ≠ 0 → ‖a x c‖ ≤ R0
  density_bounded_on_closedBall : ∀ ρ, ∃ C, ∀ᶠ x in l, ∀ u ∈ closedBall (0 : RealFourSpace) ρ, f x u ≤ C
  density_tail_integral_le : ∀ η > 0, ∃ ρ, ∀ᶠ x in l, ∫ u in (closedBall (0 : RealFourSpace) ρ)ᶜ, f x u ≤ η

theorem setIntegral_le_integral_compl_closedBall {f : RealFourSpace → ℝ} (hi : Integrable f) (h0 : ∀ u, 0 ≤ f u) {ρ ρ' : ℝ} (h : ρ' ≤ ρ)
    {E : Set RealFourSpace} (hE : E ⊆ (closedBall (0 : RealFourSpace) ρ)ᶜ) :
    ∫ u in E, f u ≤ ∫ u in (closedBall (0 : RealFourSpace) ρ')ᶜ, f u :=
  setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun u => h0 u)
    (Eventually.of_forall (hE.trans (compl_subset_compl.2 (closedBall_subset_closedBall h))))

theorem IsDensityAtomFamily.exists_pos_le_scale_of_le_energySpread {l : Filter ι} {n : ℕ} {N : ι → (RealFourSpace → ℝ) → ℝ} {f : ι → RealFourSpace → ℝ} {m : ι → Fin n → ℝ}
    {a : ι → Fin n → RealFourSpace} (h : IsDensityAtomFamily l n N f m a) (δ D : ℝ) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ l0 > 0, ∀ᶠ x in l, ∀ Λ : ChartPotentialData r s V k, (∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = N x φ) → ∀ y t, 0 < t →
      (Λ.frame y).IsInvertible → ‖Λ.frame y‖ ≤ D → δ ≤ Λ.energySpread y t → l0 ≤ t := by
  obtain ⟨Mt, hMt⟩ := h.exists_totalMass_le
  obtain ⟨η, hη, hsm⟩ := exists_scale_lower_bound_of_energySpread_ge (r := r) (s := s) (V := V) (k := k) δ Mt D hδ hD
  obtain ⟨R0, hR0⟩ := h.atoms_bounded
  obtain ⟨ρ1, hρ1⟩ := h.density_tail_integral_le (η / 2) (half_pos hη)
  set ρ := max ρ1 R0 with hρ
  obtain ⟨C, hC⟩ := h.density_bounded_on_closedBall ρ
  obtain ⟨sp, hsp, hsep⟩ := h.atoms_uniformly_separated
  have hv1 : 0 ≤ (volume : Measure RealFourSpace).real (closedBall 0 1) := measureReal_nonneg
  obtain ⟨l0, hl0, H⟩ := hsm (max C 0 * (volume : Measure RealFourSpace).real (closedBall 0 1)) sp hsp
  refine ⟨l0, hl0, ?_⟩
  filter_upwards [h.eventually_eq_density_add_atoms, hMt, hρ1, hC, hsep] with x hr hM hT hCx hS
  intro Λ hν y t ht hi hy hs
  obtain ⟨hc, hint, h0, hm, hN⟩ := hr
  obtain ⟨μ, hfin, hμ, huniv, hE⟩ := exists_finiteMeasure_density_add_atoms (f x) hc hint h0 (m x) hm (a x)
  set F := {p | ∃ c, m x c ≠ 0 ∧ p = a x c} with hFd
  have hFfin : F.Finite := (Set.finite_range (a x)).subset (by rintro p ⟨c, -, rfl⟩; exact ⟨c, rfl⟩)
  refine H Λ μ F (fun φ hφ => by rw [hν φ hφ, hN φ hφ, hμ φ hφ]) (by rw [huniv]; exact hM)
    hFfin.measurableSet ?_ ?_ y t ht hi hy hs
  · rintro p ⟨c, hc, rfl⟩ q ⟨c', hc', rfl⟩ hne; exact hS c c' hc hc' hne
  · intro y' ρ' hρ'
    have hEm : MeasurableSet (closedBall y' ρ' \ F) := measurableSet_closedBall.diff hFfin.measurableSet
    rw [hE _ hEm (fun c hc hmem => hmem.2 ⟨c, hc, rfl⟩)]
    have hB : MeasurableSet (closedBall (0 : RealFourSpace) ρ) := measurableSet_closedBall
    rw [← integral_inter_add_diff hB hint.integrableOn]
    have i1 : ∫ u in (closedBall y' ρ' \ F) ∩ closedBall 0 ρ, f x u ≤
        max C 0 * (volume : Measure RealFourSpace).real (closedBall y' ρ') := by
      have hsub : (closedBall y' ρ' \ F) ∩ closedBall 0 ρ ⊆ closedBall y' ρ' :=
        inter_subset_left.trans diff_subset
      have hfin' : volume ((closedBall y' ρ' \ F) ∩ closedBall 0 ρ) < ⊤ :=
        (measure_mono hsub).trans_lt measure_closedBall_lt_top
      calc _ ≤ ∫ u in (closedBall y' ρ' \ F) ∩ closedBall 0 ρ, max C 0 :=
            setIntegral_mono_on hint.integrableOn (integrableOn_const hfin'.ne) (hEm.inter hB)
              fun u hu => (hCx u hu.2).trans (le_max_left _ _)
        _ = max C 0 * (volume : Measure RealFourSpace).real ((closedBall y' ρ' \ F) ∩ closedBall 0 ρ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_closedBall_lt_top.ne)
            (le_max_right _ _)
    have i2 : ∫ u in (closedBall y' ρ' \ F) \ closedBall 0 ρ, f x u ≤ η / 2 :=
      (setIntegral_le_integral_compl_closedBall hint h0 (le_max_left ρ1 R0) (fun u hu => hu.2)).trans hT
    have h4 := Measure.addHaar_real_closedBall' (volume : Measure RealFourSpace) y' hρ'
    rw [finrank_euclideanSpace_fin] at h4
    rw [h4] at i1
    have : max C 0 * (ρ' ^ 4 * (volume : Measure RealFourSpace).real (closedBall 0 1)) =
      max C 0 * (volume : Measure RealFourSpace).real (closedBall 0 1) * ρ' ^ 4 := by ring
    linarith

theorem IsDensityAtomFamily.exists_norm_le_and_scale_le_of_le_energySpread {l : Filter ι} {n : ℕ} {N : ι → (RealFourSpace → ℝ) → ℝ} {f : ι → RealFourSpace → ℝ} {m : ι → Fin n → ℝ}
    {a : ι → Fin n → RealFourSpace} (h : IsDensityAtomFamily l n N f m a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ᶠ x in l, ∀ Λ : ChartPotentialData r s V k, (∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = N x φ) →
      (∀ y v, ‖(Λ.frame y).inverse v‖ = ‖v‖) → ∀ y t, 0 < t → δ ≤ Λ.energySpread y t → ‖y‖ ≤ R ∧ t ≤ R := by
  obtain ⟨Mt, hMt⟩ := h.exists_totalMass_le
  obtain ⟨η, hη, hlg⟩ := exists_norm_and_scale_le_of_energySpread_ge (r := r) (s := s) (V := V) (k := k) δ Mt hδ
  obtain ⟨R0, hR0⟩ := h.atoms_bounded
  obtain ⟨ρ1, hρ1⟩ := h.density_tail_integral_le η hη
  set ρ := max (max ρ1 R0) 0 with hρ
  obtain ⟨R, H⟩ := hlg ρ (le_max_right _ _)
  refine ⟨R, ?_⟩
  filter_upwards [h.eventually_eq_density_add_atoms, hMt, hR0, hρ1] with x hr hM hR hT
  intro Λ hν hiso y t ht hs
  obtain ⟨hc, hint, h0, hm, hN⟩ := hr
  obtain ⟨μ, hfin, hμ, huniv, hE⟩ := exists_finiteMeasure_density_add_atoms (f x) hc hint h0 (m x) hm (a x)
  refine H Λ μ (fun φ hφ => by rw [hν φ hφ, hN φ hφ, hμ φ hφ]) (by rw [huniv]; exact hM) hiso ?_ y t ht hs
  rw [hE _ measurableSet_closedBall.compl (fun c hc hmem => hmem (mem_closedBall_zero_iff.2
    ((hR c hc).trans ((le_max_right _ _).trans (le_max_left _ _)))))]
  exact (setIntegral_le_integral_compl_closedBall hint h0 ((le_max_left _ _).trans (le_max_left _ _)) subset_rfl).trans hT

end DensityAtomFamilyConvergence
end MonopoleEquations
