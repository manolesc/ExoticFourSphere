import MonopoleEquations.RadialAndCylinderGauges.ScaledDerivBigONearOriginClosure
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DerivsConstPlusBigOUpTo

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
variable {A'' : Type} [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']

theorem eqOn_fderiv_apply_of_eqOn {ρ : ℝ} {f g : ℂ → A} (he : Set.EqOn f g (puncturedDisc (2 * ρ))) (v : ℂ) :
    Set.EqOn (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ g z v) (puncturedDisc (2 * ρ)) := fun z hz => by
  simp only
  rw [(he.eventuallyEq_of_mem ((isOpen_puncturedDisc _).mem_nhds hz)).fderiv_eq]

theorem derivsConstPlusBigOUpTo_congr (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (j : ℕ) {f g : ℂ → A}, DerivsConstPlusBigOUpTo β ρ j f → Set.EqOn f g (puncturedDisc (2 * ρ)) → DerivsConstPlusBigOUpTo β ρ j g := by
  have h0 : ∀ {f g : ℂ → A}, (∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c) → Set.EqOn f g (puncturedDisc (2 * ρ)) →
      ∃ c, ScaledDerivBigONearOrigin β ρ fun z => g z - c := fun ⟨c, hc⟩ he =>
    ⟨c, scaledDerivBigONearOrigin_congr hO hρ hc fun z hz => by simp only [he hz]⟩
  intro j
  induction j with
  | zero => exact fun h he => h0 h he
  | succ j ih => exact fun h he => ⟨h0 h.1 he, ih h.2.1 (eqOn_fderiv_apply_of_eqOn he 1), ih h.2.2 (eqOn_fderiv_apply_of_eqOn he Complex.I)⟩

theorem derivsConstPlusBigOUpTo_add (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (j : ℕ) {f g : ℂ → A}, DerivsConstPlusBigOUpTo β ρ j f → DerivsConstPlusBigOUpTo β ρ j g → DerivsConstPlusBigOUpTo β ρ j fun z => f z + g z := by
  have h0 : ∀ {f g : ℂ → A}, (∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c) → (∃ c, ScaledDerivBigONearOrigin β ρ fun z => g z - c) →
      ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z + g z - c := fun ⟨c, hc⟩ ⟨c', hc'⟩ =>
    ⟨c + c', scaledDerivBigONearOrigin_congr hO hρ (scaledDerivBigONearOrigin_add hO hρ hc hc') fun z _ => by abel⟩
  intro j
  induction j with
  | zero => exact fun hf hg => h0 hf hg
  | succ j ih =>
    intro f g hf hg
    refine ⟨h0 hf.1 hg.1, derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.1 hg.2.1) fun z hz => ?_,
      derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.2 hg.2.2) fun z hz => ?_⟩
    · exact (fderiv_add_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) (differentiableAt_of_derivsConstPlusBigOUpTo hg hz) 1).symm
    · exact (fderiv_add_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) (differentiableAt_of_derivsConstPlusBigOUpTo hg hz) Complex.I).symm

theorem derivsConstPlusBigOUpTo_clm_comp (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) (L : A →L[ℝ] A') :
    ∀ (j : ℕ) {f : ℂ → A}, DerivsConstPlusBigOUpTo β ρ j f → DerivsConstPlusBigOUpTo β ρ j fun z => L (f z) := by
  have h0 : ∀ {f : ℂ → A}, (∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c) →
      ∃ c, ScaledDerivBigONearOrigin β ρ fun z => L (f z) - c := fun ⟨c, hc⟩ =>
    ⟨L c, scaledDerivBigONearOrigin_congr hO hρ (scaledDerivBigONearOrigin_clm_comp hO hρ hc L) fun z _ => by simp only [map_sub]⟩
  intro j
  induction j with
  | zero => exact fun hf => h0 hf
  | succ j ih =>
    intro f hf
    refine ⟨h0 hf.1, derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.1) fun z hz => ?_,
      derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.2) fun z hz => ?_⟩
    · exact (fderiv_clm_comp_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) L 1).symm
    · exact (fderiv_clm_comp_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) L Complex.I).symm

theorem derivsConstPlusBigOUpTo_bilinear (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (L : A →L[ℝ] A' →L[ℝ] A'') :
    ∀ (j : ℕ) {f : ℂ → A} {g : ℂ → A'}, DerivsConstPlusBigOUpTo β ρ j f → DerivsConstPlusBigOUpTo β ρ j g →
      DerivsConstPlusBigOUpTo β ρ j fun z => L (f z) (g z) := by
  have h0 : ∀ {j : ℕ} {f : ℂ → A} {g : ℂ → A'}, DerivsConstPlusBigOUpTo β ρ j f → DerivsConstPlusBigOUpTo β ρ j g →
      ∃ c, ScaledDerivBigONearOrigin β ρ fun z => L (f z) (g z) - c := by
    intro j f g hf hg
    obtain ⟨c, hc⟩ := derivsConstPlusBigOUpTo_exists_sub_const hf
    obtain ⟨c', hc'⟩ := derivsConstPlusBigOUpTo_exists_sub_const hg
    have t1 := scaledDerivBigONearOrigin_bilinear hO hρ hc (scaledDerivBigONearOrigin_zero_of_derivsConstPlusBigOUpTo hO hρ hβ hg) L
    rw [add_zero] at t1
    refine ⟨L c c', scaledDerivBigONearOrigin_congr hO hρ (scaledDerivBigONearOrigin_add hO hρ t1 (scaledDerivBigONearOrigin_clm_comp hO hρ hc' (L c))) fun z _ => ?_⟩
    simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
  intro j
  induction j with
  | zero => exact fun hf hg => h0 hf hg
  | succ j ih =>
    intro f g hf hg
    refine ⟨h0 hf hg, derivsConstPlusBigOUpTo_congr hO hρ j (derivsConstPlusBigOUpTo_add hO hρ j (ih hf.2.1 (derivsConstPlusBigOUpTo_of_succ j hg))
        (ih (derivsConstPlusBigOUpTo_of_succ j hf) hg.2.1)) fun z hz => ?_,
      derivsConstPlusBigOUpTo_congr hO hρ j (derivsConstPlusBigOUpTo_add hO hρ j (ih hf.2.2 (derivsConstPlusBigOUpTo_of_succ j hg))
        (ih (derivsConstPlusBigOUpTo_of_succ j hf) hg.2.2)) fun z hz => ?_⟩
    · exact (fderiv_bilinear_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) (differentiableAt_of_derivsConstPlusBigOUpTo hg hz) L 1).symm
    · exact (fderiv_bilinear_apply (differentiableAt_of_derivsConstPlusBigOUpTo hf hz) (differentiableAt_of_derivsConstPlusBigOUpTo hg hz) L Complex.I).symm

theorem derivsConstPlusBigOUpTo_radialMomentIntegral (hO : ScaledDerivBigOCalculus) (hR : RadialMomentIntegralBounds) {β ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∀ (j : ℕ) {f : ℂ → A}, DerivsConstPlusBigOUpTo β ρ j f → ∀ k : ℕ, DerivsConstPlusBigOUpTo β ρ j (radialMomentIntegral k f) := by
  have hk : ∀ (a : ℝ) (k : ℕ), 0 ≤ a → -1 < a + (k : ℝ) := fun a k ha => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h0 : ∀ {f : ℂ → A} (k : ℕ), (∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c) →
      ∃ c, ScaledDerivBigONearOrigin β ρ fun z => radialMomentIntegral k f z - c := by
    intro f k ⟨c, hc⟩
    have r := hR A β ρ k (fun z => f z - c) hρ (hk β k hβ.le) hc
    refine ⟨((k : ℝ) + 1)⁻¹ • c, scaledDerivBigONearOrigin_congr hO hρ r.1 fun z hz => ?_⟩
    have e := (r.2.1 z hz).2.2 c
    rw [eq_sub_iff_add_eq, ← e]
    congr 1
    funext x
    simp
  intro j
  induction j with
  | zero => exact fun hf k => h0 k hf
  | succ j ih =>
    intro f hf k
    have r := hR A 0 ρ k f hρ (hk 0 k le_rfl) (scaledDerivBigONearOrigin_zero_of_derivsConstPlusBigOUpTo hO hρ hβ hf)
    exact ⟨h0 k hf.1, derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.1 (k + 1)) fun z hz => (r.2.1 z hz).1.symm,
      derivsConstPlusBigOUpTo_congr hO hρ j (ih hf.2.2 (k + 1)) fun z hz => (r.2.1 z hz).2.1.symm⟩

theorem derivsConstPlusBigOUpTo_of_contDiffOn (hO : ScaledDerivBigOCalculus) {β ρ : ℝ} (hρ : 0 < ρ) (hβ1 : β < 1) :
    ∀ (j : ℕ) {f : ℂ → A}, ContDiffOn ℝ ∞ f (ball 0 (2 * ρ)) → DerivsConstPlusBigOUpTo β ρ j f := by
  have h0 : ∀ {f : ℂ → A}, ContDiffOn ℝ ∞ f (ball 0 (2 * ρ)) → ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c :=
    fun hf => ⟨_, scaledDerivBigONearOrigin_of_le hO hρ (scaledDerivBigONearOrigin_of_contDiffOn hO hρ hf).2 hβ1.le⟩
  intro j
  induction j with
  | zero => exact fun hf => h0 hf
  | succ j ih =>
    exact fun hf => ⟨h0 hf, ih (contDiffOn_fderiv_apply isOpen_ball hf 1), ih (contDiffOn_fderiv_apply isOpen_ball hf Complex.I)⟩

end DerivsConstPlusBigOUpTo
end MonopoleEquations
