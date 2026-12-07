import MonopoleEquations.BubblingCompactness.EnergyConcentrationPoints
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorConcentration
open SmoothLocalConvergenceGaugeFields LocalSolutionJetBounds

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
  {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {ψ : ι → RealFourSpace → W} {U : Set RealFourSpace} {e' : Frame}

theorem tendstoSmoothLocally_add [Fact TendstoSmoothLocallyProperties] {O : Set RealFourSpace} {f f' : ι → RealFourSpace → ℝ} {g g' : RealFourSpace → ℝ}
    (hf : TendstoSmoothLocally (l : Filter ι) O f g) (hg : TendstoSmoothLocally (l : Filter ι) O f' g') :
    TendstoSmoothLocally (l : Filter ι) O (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_)
    (fun x hx => (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally hf x hx).add (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally hg x hx))
  obtain ⟨R, hR, u, u'⟩ := SmoothLocalConvergenceGaugeFields.exists_uniformContDiffBound_ball_pair (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally hg) x hx k
  exact ⟨R, hR, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace ℝ ℝ ℝ (l : Filter ι) _).2.2.1 k f f' u u'⟩

theorem fieldJetBound_of_localJetBounds {D : LocalConfiguration r s V} {ψ : RealFourSpace → W} {S : Set RealFourSpace} {C : ℕ → ℝ → ℝ} {κ : ℝ}
    (hL : LocalJetBounds P ρ D ψ S C κ) {y : RealFourSpace} (hy : y ∈ S) (d : ℕ) (M : ℕ → ℝ)
    (hM : ∀ k ≤ d, fieldSpinorJetNormSq ρ D.frame D.potential ψ k y ≤ M k) :
    D.FieldJetBound P d y (1 + κ + √(∑ k ∈ Finset.range (d + 1), |M k|)) :=
  LocalSolutionJetBounds.fieldJetBound_of_jetNormSq_le P D y d κ _ (hL.norm_spinor_le y hy) fun k hk => (hL.jetNormSq_le_fieldSpinorJetNormSq y hy k).trans ((hM k hk).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))))

theorem eventually_fieldJetBound_of_bounded {x : RealFourSpace} {R : ℝ} {C : ℕ → ℝ → ℝ} {κ : ℝ}
    (hL : ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ)
    (hM : ∀ k, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) :
    ∀ d, ∃ t, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R, (D n).FieldJetBound P d y t := by
  intro d
  choose M hM' using hM
  refine ⟨1 + κ + √(∑ k ∈ Finset.range (d + 1), |M k|), ?_⟩
  have hall : ∀ᶠ n in (l : Filter ι), ∀ k ∈ Finset.range (d + 1), ∀ y ∈ ball x R,
      fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M k := (Filter.eventually_all_finset _).2 fun k _ => hM' k
  filter_upwards [hall, hL] with n hn hLn y hy
  exact fieldJetBound_of_localJetBounds hLn hy d M fun k hk => hn k (Finset.mem_range.2 (by omega)) y hy

theorem fieldJetBound_withZeroSpinor {D : LocalConfiguration r s V} {d : ℕ} {y : RealFourSpace} {t : ℝ} (h : D.FieldJetBound P d y t) :
    (withZeroSpinor D).FieldJetBound P d y t := by
  refine ⟨h.fieldStrength_jetLe, fun I hI => ?_⟩
  have ht : 0 ≤ t := by
    have h1 := h.spinor_jetLe [] (by simp at hI ⊢; omega)
    simp only [iteratedCovariantDerivAlong, List.length_nil, zero_add, pow_one] at h1
    exact (norm_nonneg _).trans h1
  simp only [withZeroSpinor, iteratedCovariantDerivAlong_zero, Pi.zero_apply, norm_zero]
  exact pow_nonneg ht _

theorem exists_ball_jet_bounded_of_not_isConcentrationPoint [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact ConcentrationSetLocallyFinite] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {x : RealFourSpace} (hx : x ∈ U)
    (hnc : ¬ IsConcentrationPoint (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) x) :
    ∃ R > 0, ball x R ⊆ U ∧ ∃ (C : ℕ → ℝ → ℝ) (κ : ℝ),
      (∀ k, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
      ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ := by
  obtain ⟨R0, hR0, hbU, C, hB, κ, hL⟩ := exists_ball_jetDensityFamily hρ hH he' hcv hx
  have hCS := (Fact.out : ConcentrationSetLocallyFinite) ι l C _ _ (ball x R0) e' hB
  have hxc : x ∈ ball x R0 \
      concentrationSet (l : Filter ι) (fun n => fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) (ball x R0) :=
    ⟨mem_ball_self hR0, fun h => hnc ((isConcentrationPoint_fieldStrengthNormSq_iff hρ hH he' hcv hx).2 h.2)⟩
  obtain ⟨ρ1, h1, hM⟩ := hCS.2.2 x hxc
  refine ⟨min ρ1 R0, lt_min h1 hR0, (ball_subset_ball (min_le_right _ _)).trans hbU, C, κ,
    fun k => ?_, hL.mono fun n hn => hn.mono isOpen_ball (ball_subset_ball (min_le_right _ _))⟩
  obtain ⟨M, hMk⟩ := hM k
  exact ⟨M, hMk.mono fun n hn y hy => hn y (ball_subset_ball (min_le_left _ _) hy)⟩

theorem exists_ball_inter_concentrationSet_subset_singleton [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact ConcentrationSetLocallyFinite] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ρ0 > 0, ball x ρ0 ⊆ U ∧ ball x ρ0 ∩ concentrationSet (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) U ⊆ {x} := by
  obtain ⟨R0, hR0, hbU, C, hB, -, -⟩ := exists_ball_jetDensityFamily hρ hH he' hcv hx
  have hCS := (Fact.out : ConcentrationSetLocallyFinite) ι l C _ _ (ball x R0) e' hB
  obtain ⟨ρc, hρc, hsub, hiso⟩ := hCS.1 x (mem_ball_self hR0)
  exact ⟨ρc, hρc, hsub.trans hbU, fun y hy =>
    hiso ⟨hy.1, hsub hy.1, (isConcentrationPoint_fieldStrengthNormSq_iff hρ hH he' hcv hy.2.1).1 hy.2.2⟩⟩

theorem exists_tendstoSmoothLocally_fieldSpinorJetNormSq [Fact TendstoSmoothLocallyProperties] [Fact JetNormSqLimitExists] [Fact AssociatedSectionJetsConverge] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) {act : GaugeAmbientAlgebra r s → W →L[ℝ] W}
    (hact : IsSmoothOrthogonalAction act ρ) {O : Set RealFourSpace} (he : e'.IsSmoothOn O)
    (hcv : TendstoSmoothLocally (l : Filter ι) O (fun n => (D n).frame) e')
    (hbd : ∀ x ∈ O, ∃ R > 0, ∃ (C : ℕ → ℝ → ℝ) (κ : ℝ),
      (∀ k, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
      ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ) :
    ∃ j' : ℕ → RealFourSpace → ℝ, ∀ k, TendstoSmoothLocally (l : Filter ι) O (fun n => fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k) (j' k) := by
  have hok : EventuallySmoothLocally (l : Filter ι) D O := fun x hx => by
    obtain ⟨R, hR, C, κ, -, hL⟩ := hbd x hx
    exact ⟨R, hR, hL.mono fun n hn => hn.restrict_isSmooth⟩
  have hJ : EventuallyJetBoundedLocally P (l : Filter ι) D O := fun x hx => by
    obtain ⟨R, hR, C, κ, hM, hL⟩ := hbd x hx
    exact ⟨R, hR, eventually_fieldJetBound_of_bounded hL hM⟩
  have hok0 : EventuallySmoothLocally (l : Filter ι) (fun n => withZeroSpinor (D n)) O := fun x hx => by
    obtain ⟨R, hR, hev⟩ := hok x hx
    exact ⟨R, hR, hev.mono fun n hn => ⟨hn.frame_isSmoothOn, hn.potential_contDiffOn, contDiffOn_const⟩⟩
  have hJ0 : EventuallyJetBoundedLocally P (l : Filter ι) (fun n => withZeroSpinor (D n)) O := fun x hx => by
    obtain ⟨R, hR, hd⟩ := hJ x hx
    exact ⟨R, hR, fun d => by
      obtain ⟨t, ht⟩ := hd d
      exact ⟨t, ht.mono fun n hn y hy => fieldJetBound_withZeroSpinor (hn y hy)⟩⟩
  obtain ⟨j0, hj0⟩ := (Fact.out : JetNormSqLimitExists) r s V P τ hP ι l (fun n => withZeroSpinor (D n)) O e' he hok0 hcv hJ0
  have hX : ∀ x ∈ O, ∃ R > 0, ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι),
      ContDiffOn ℝ ∞ (ψ n) (ball x R) ∧ ∀ y ∈ ball x R,
        iteratedCovariantDerivNormSq (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) k (ψ n) y ≤ C := by
    intro x hx
    obtain ⟨R, hR, C, κ, hM, hL⟩ := hbd x hx
    refine ⟨R, hR, fun k => ?_⟩
    cases k with
    | zero =>
      exact ⟨κ ^ 2, hL.mono fun n hn => ⟨hn.contDiffOn_section, fun y hy => by
        rw [LocalSolutionJetBounds.iteratedCovariantDerivNormSq_zero]; exact pow_le_pow_left₀ (norm_nonneg _) (hn.norm_section_le y hy) 2⟩⟩
    | succ m =>
      obtain ⟨M, hMm⟩ := hM m
      refine ⟨M, (hMm.and hL).mono fun n hn => ⟨hn.2.contDiffOn_section, fun y hy => ?_⟩⟩
      rw [fderiv_act_toGaugeAlgebra_eq_associatedConnection hact]
      have h1 := fieldSpinorJetNormSq_eq_jetNormSq_add P ρ (D n) (ψ n) m y
      have h0 := LocalSolutionJetBounds.jetNormSq_nonneg P (withZeroSpinor (D n)) m y
      linarith [hn.1 y hy]
  obtain ⟨jX, hjX⟩ := (Fact.out : AssociatedSectionJetsConverge) r s V P τ hP ι l D O e' W act ψ he hok hcv hJ
    hact.contDiff hact.map_one hact.norm_apply_and_map_mul_of_mem_unitary hX
  refine ⟨fun k y => j0 k y + jX (k + 1) y, fun k =>
    TendstoSmoothLocally.congr_of_forall_eq (tendstoSmoothLocally_add (hj0 k) (hjX (k + 1))) (fun n y => ?_) (fun _ => rfl)⟩
  show (withZeroSpinor (D n)).jetNormSq P k y +
    iteratedCovariantDerivNormSq (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) (k + 1) (ψ n) y = _
  rw [fderiv_act_toGaugeAlgebra_eq_associatedConnection hact, fieldSpinorJetNormSq_eq_jetNormSq_add P]

end FieldSpinorConcentration
end MonopoleEquations
