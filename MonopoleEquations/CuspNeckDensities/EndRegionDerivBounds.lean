import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

theorem rampedModulus_six_eq_baseModulus (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.rampedModulus 6 = P.baseModulus := (hP.coordinateFamilySpec.contDiff_rampedModulus.2 6).2.1 (by norm_num)

theorem periodLatticePoint_six_re (P : LengthIndependentData) (hP : P.StandardHypotheses) (B : ℝ) (j k : ℤ) :
    (P.periodLatticePoint 6 B j k).re = (2 * j + k) * (P.baseModulus / 2 + B) := by
  have h2 : smoothStep (6 - 2) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have h4 : smoothStep (6 - 4) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  simp [LengthIndependentData.periodLatticePoint, rampedModulus_six_eq_baseModulus P hP, h2, h4, LengthIndependentData.rotationAngle]
  ring

theorem periodLatticePoint_six_im (P : LengthIndependentData) (hP : P.StandardHypotheses) (B : ℝ) (j k : ℤ) :
    (P.periodLatticePoint 6 B j k).im = 2 * π * k - (2 * j + k) * (4 * π / 3) := by
  have h2 : smoothStep (6 - 2) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have h4 : smoothStep (6 - 4) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have h5 : smoothStep (6 - 5) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  simp [LengthIndependentData.periodLatticePoint, rampedModulus_six_eq_baseModulus P hP, h2, h4, h5, LengthIndependentData.rotationAngle]
  ring

theorem exists_contDiff_inverse_complexCoordinate_six (P : LengthIndependentData) (hP : P.StandardHypotheses) [Fact SmoothDiffeoFamilyClosure] {B : ℝ} (hB : P.baseBound ≤ B) :
    ∃ Zi : ℂ → ℂ, ContDiff ℝ ∞ Zi ∧ ContDiff ℝ ∞ (P.complexCoordinate 6 B) ∧ (∀ w, P.complexCoordinate 6 B (Zi w) = w) ∧
      ∀ x, Zi (P.complexCoordinate 6 B x) = x := by
  obtain ⟨g, hg⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hW : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd
  have hp : ((6 : ℝ), B) ∈ P.admissibleParams := by show P.baseBound - 1 < B; linarith
  have hD := @Fact.out SmoothDiffeoFamilyClosure _
  unfold SmoothDiffeoFamilyClosure at hD
  have D := @hD (ℝ × ℝ) ℝ ℂ _ _ _ _ _ _ P.admissibleParams (fun p => P.complexCoordinate p.1 p.2) g (fun p => P.complexCoordinate p.1 p.2) g
  have h1 := (D.2.2.2 hW hg _ hp).1
  have D' := @hD (ℝ × ℝ) ℝ ℂ _ _ _ _ _ _ P.admissibleParams g (fun p => P.complexCoordinate p.1 p.2) g (fun p => P.complexCoordinate p.1 p.2)
  have h2 := (D'.2.2.2 hW (D.2.1 hg) _ hp).1
  have e1 := hg.right_inv _ hp
  have e2 := hg.left_inv _ hp
  simp only at h1 e1 e2
  exact ⟨g (6, B), h2, h1, e1, e2⟩

theorem exists_finset_card_le_of_preimage_latticePoint (P : LengthIndependentData) (hP : P.StandardHypotheses) {B : ℝ} (hB : P.baseBound ≤ B) (Zi : ℂ → ℂ)
    (hZi : ∀ w, P.complexCoordinate 6 B (Zi w) = w) (Z0 : ℂ) {r : ℝ} (hr : 0 < r) (hr2 : 2 * r < P.baseModulus / 2 + B) (ξ : ℂ) :
    ∃ T : Finset ℂ, (T.card : ℝ) ≤ r / π + 1 ∧
      ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, Zi (Z0 + r * ξ') = ξ + rectangularLatticePoint P.baseModulus j k) → ξ' ∈ T := by
  classical
  by_cases h : ∃ ξ1 ∈ ball (0 : ℂ) 1, ∃ j k, Zi (Z0 + r * ξ1) = ξ + rectangularLatticePoint P.baseModulus j k
  swap
  · refine ⟨∅, ?_, fun ξ' hξ' h' => (h ⟨ξ', hξ', h'⟩).elim⟩
    simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨ξ1, hξ1, j1, k1, e1⟩ := h
  set N : ℤ := ⌊r / (2 * π)⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (by positivity)
  have hNle : (N : ℝ) ≤ r / (2 * π) := Int.floor_le _
  refine ⟨(Finset.Icc (-N) N).image (fun n : ℤ => ξ1 + ((4 * π * n / r : ℝ) : ℂ) * I), ?_, ?_⟩
  · have h1 : (((Finset.Icc (-N) N).image (fun n : ℤ => ξ1 + ((4 * π * n / r : ℝ) : ℂ) * I)).card : ℝ) ≤
        ((Finset.Icc (-N) N).card : ℝ) := by exact_mod_cast Finset.card_image_le
    have h2 : ((Finset.Icc (-N) N).card : ℝ) = 2 * N + 1 := by
      rw [Int.card_Icc]
      have : (0 : ℤ) ≤ N + 1 - -N := by omega
      have h3 : ((N + 1 - -N).toNat : ℤ) = N + 1 - -N := Int.toNat_of_nonneg this
      have h4 : (((N + 1 - -N).toNat : ℤ) : ℝ) = ((N + 1 - -N : ℤ) : ℝ) := by rw [h3]
      push_cast at h4
      rw [h4]; ring
    have hpi : 0 < π := Real.pi_pos
    have h5 : 2 * (N : ℝ) ≤ r / π := by
      have := mul_le_mul_of_nonneg_left hNle (by norm_num : (0:ℝ) ≤ 2)
      calc 2 * (N : ℝ) ≤ 2 * (r / (2 * π)) := this
        _ = r / π := by field_simp
    linarith
  · rintro ξ' hξ' ⟨j, k, e⟩
    have hd := hP.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 B (by linarith) ξ
    have hZ' : Z0 + r * ξ' = P.complexCoordinate 6 B ξ + P.periodLatticePoint 6 B j k := by rw [← (hd j k).1, ← e, hZi]
    have hZ1 : Z0 + r * ξ1 = P.complexCoordinate 6 B ξ + P.periodLatticePoint 6 B j1 k1 := by rw [← (hd j1 k1).1, ← e1, hZi]
    have hre' := congrArg Complex.re hZ'
    have hre1 := congrArg Complex.re hZ1
    have him' := congrArg Complex.im hZ'
    have him1 := congrArg Complex.im hZ1
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
      periodLatticePoint_six_re P hP, periodLatticePoint_six_im P hP] at hre' hre1 him' him1
    have hb' : ‖ξ'‖ < 1 := mem_ball_zero_iff.1 hξ'
    have hb1 : ‖ξ1‖ < 1 := mem_ball_zero_iff.1 hξ1
    have a1 := Complex.abs_re_le_norm ξ'
    have a2 := Complex.abs_re_le_norm ξ1
    have a3 := Complex.abs_im_le_norm ξ'
    have a4 := Complex.abs_im_le_norm ξ1
    have hL : 0 < P.baseModulus / 2 + B := by linarith
    set m : ℤ := 2 * (j - j1) + (k - k1) with hm
    have hmr : (m : ℝ) * (P.baseModulus / 2 + B) = r * (ξ'.re - ξ1.re) := by
      rw [hm]; push_cast; linarith
    have hlt : |(m : ℝ)| * (P.baseModulus / 2 + B) < 1 * (P.baseModulus / 2 + B) := by
      rw [← abs_of_pos hL, ← abs_mul, hmr, abs_mul, abs_of_pos hL, abs_of_pos hr]
      have : |ξ'.re - ξ1.re| < 2 := by
        have := abs_sub ξ'.re ξ1.re; linarith
      nlinarith
    have hm1 := lt_of_mul_lt_mul_right hlt hL.le
    have hm0 : m = 0 := by
      have := abs_lt.1 hm1
      have e1 : m < 1 := by exact_mod_cast this.2
      have e2 : -1 < m := by exact_mod_cast this.1
      omega
    have hkk : (k : ℝ) - k1 = -2 * (j - j1) := by
      have : ((m : ℤ) : ℝ) = 0 := by rw [hm0]; simp
      rw [hm] at this; push_cast at this; linarith
    have hre0 : ξ'.re = ξ1.re := by
      have : r * (ξ'.re - ξ1.re) = 0 := by rw [← hmr, hm0]; simp
      have := (mul_eq_zero.1 this).resolve_left hr.ne'
      linarith
    have him0 : r * (ξ'.im - ξ1.im) = 4 * π * ((j1 : ℝ) - j) := by
      have : r * (ξ'.im - ξ1.im) = 2 * π * (k - k1) - ((2 * j + k) - (2 * j1 + k1)) * (4 * π / 3) := by
        linarith
      rw [this]
      have h' : ((2 * j + k : ℝ) - (2 * j1 + k1)) = 0 := by linarith
      rw [h', hkk]; ring
    rw [Finset.mem_image]
    refine ⟨j1 - j, ?_, ?_⟩
    · have hpi : 0 < π := Real.pi_pos
      have hdi : |ξ'.im - ξ1.im| < 2 := by have := abs_sub ξ'.im ξ1.im; linarith
      have hn : |4 * π * ((j1 : ℝ) - j)| < 2 * r := by
        rw [← him0, abs_mul, abs_of_pos hr]; nlinarith
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * π)] at hn
      have hn' : |((j1 : ℝ) - j)| < r / (2 * π) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have := abs_lt.1 hn'
      rw [Finset.mem_Icc]
      constructor
      · have : -(((j1 - j : ℤ)) : ℝ) ≤ r / (2 * π) := by push_cast; linarith
        have : -(j1 - j) ≤ N := Int.le_floor.2 (by exact_mod_cast this)
        omega
      · exact Int.le_floor.2 (by push_cast; linarith)
    · apply Complex.ext
      · simp [hre0]
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        push_cast
        field_simp
        linarith

theorem exists_jetBoundedOn_of_hasUniformDerivBounds {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E} {g : ι → E → A} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, 1 ≤ C ∧ ∀ i, JetBoundedOn k C (S i) (g i) := by
  obtain ⟨hs, C, hC, hb⟩ := h
  refine ⟨C + 1, by linarith, fun i x hx => ⟨hs i x hx, fun j hj => ?_⟩⟩
  have := hb i x hx j hj
  simp only [Pi.one_apply, mul_one] at this
  linarith

theorem hasUniformDerivBounds_of_jetBoundedOn {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C : ℝ} {S : ι → Set E} {g : ι → E → A} (h : ∀ i, JetBoundedOn k C (S i) (g i))
    (hC : 0 ≤ C) : HasUniformDerivBounds k S 1 g :=
  ⟨fun i x hx => (h i x hx).1, C, hC, fun i x hx j hj => by simpa using (h i x hx).2 j hj⟩

theorem jetBoundedOn_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C C' : ℝ} {S : Set E} {g : E → A} (h : JetBoundedOn k C S g) (hC : C ≤ C') :
    JetBoundedOn k C' S g := fun x hx => ⟨(h x hx).1, fun j hj => ((h x hx).2 j hj).trans hC⟩

theorem fibreData_coord (P : LengthIndependentData) (t τ B : ℝ) : (P.fibreData t τ B).coord = P.complexCoordinate τ B := rfl
theorem fibreData_logDensity (P : LengthIndependentData) (t τ B : ℝ) : (P.fibreData t τ B).logDensity = P.density t τ B := rfl
theorem fibreData_phaseDifferential (P : LengthIndependentData) (t τ B : ℝ) : (P.fibreData t τ B).phaseDifferential = P.phaseForm τ := rfl

theorem phaseForm_six_eq_fderiv_cuspDepth (P : LengthIndependentData) (x : ℂ) :
    P.phaseForm 6 x = fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) x := by
  have h : smoothStep 6 = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  simp [LengthIndependentData.phaseForm, h]

theorem isSmoothNear_of_contDiff {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : E → A} (h : ContDiff ℝ ∞ f) (x : E) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun y => h.contDiffAt

theorem jetBoundedOn_of_eventuallyEq_zero {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C : ℝ} {S : Set E} {f : E → A} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, f =ᶠ[𝓝 x] fun _ => 0) : JetBoundedOn k C S f := by
  intro x hx
  refine ⟨?_, fun j _ => ?_⟩
  · filter_upwards [(h x hx).eventually_nhds] with y hy
    exact (contDiffAt_const).congr_of_eventuallyEq hy
  · rw [((h x hx).iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hC

theorem carriesHolomorphicallyAt_rescaled_of_eventuallyEq {D' : HolomorphicFibreData} {Zi : ℂ → ℂ} (hZi : ContDiff ℝ ∞ Zi) (hR : ∀ w, D'.coord (Zi w) = w)
    {Z0 : ℂ} {r : ℝ} (hr : 0 < r) {Uh : ℂ → ℝ} {ph : ℂ → ℂ} {ξ : ℂ}
    (hU : ∀ᶠ y in 𝓝 ξ, D'.logDensity (Zi (Z0 + r * y)) + 2 * Real.log r = Uh y)
    (hα : ∀ᶠ y in 𝓝 ξ, (D'.phaseDifferential (Zi (Z0 + r * y))).comp (fderiv ℝ (fun y => Zi (Z0 + r * y)) y) =
      fderiv ℝ ph y) :
    CarriesHolomorphicallyAt ⟨fun y => y, Uh, fderiv ℝ ph⟩ D' (fun y => Zi (Z0 + r * y)) ξ := by
  have hd : ∀ w : ℂ, deriv (fun w : ℂ => Z0 + (r : ℂ) * w) w = r := by
    intro w; simp
  refine ⟨fun w => Z0 + r * w, fun _ => 0, ?_, ?_, analyticAt_const, ?_, ?_⟩
  · exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  · rw [hd]; exact_mod_cast hr.ne'
  · exact isSmoothNear_of_contDiff (hZi.comp (contDiff_const.add (contDiff_const.mul contDiff_id))) ξ
  · filter_upwards [hU, hα] with y h1 h2
    refine ⟨hR _, ?_, ?_⟩
    · simp only [hd]
      have : logNorm (r : ℂ) = Real.log r := by
        simp [logNorm, Complex.norm_real, abs_of_pos hr]
      rw [this]; exact h1
    · rw [h2]
      have : ((fun _ : ℂ => (0 : ℂ)) ∘ fun y : ℂ => y) = fun _ => 0 := rfl
      simp [this]

section
variable {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem hasUniformDerivBounds_const [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (c : ι → A) (C : ℝ) (hc : ∀ i, ‖c i‖ ≤ C) :
    HasUniformDerivBounds k S 1 (fun i _ => c i) := by
  have h := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact (@h ι E A A A _ _ _ _ _ _ _ _ k S 1 1).1 c ⟨C, fun i => by simpa using hc i⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_affine [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (c : ι → A) (L : ι → (E →L[ℝ] A)) (C : ℝ)
    (hc : ∀ i, ‖L i‖ ≤ C ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C) : HasUniformDerivBounds k S 1 (fun i x => c i + L i x) := by
  have h := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact (@h ι E A A A _ _ _ _ _ _ _ _ k S 1 1).2.1 c L ⟨C, fun i => by simpa using hc i⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_congr [Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (hg : HasUniformDerivBounds k S w g)
    (h : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' := by
  have h0 := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h0
  exact (@h0 ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.1 g g' hg h

theorem hasUniformDerivBounds_reindex [Fact UniformDerivBoundsClosedUnderAlgebra] {κ : Type} {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (p : κ → ι) : HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p) := by
  have h0 := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h0
  exact (@h0 ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.1 g p hg

theorem hasUniformDerivBounds_add [Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A} (hg : HasUniformDerivBounds k S w g)
    (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  have h0 := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h0
  exact ((@h0 ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.1 g g' hg hg').1

theorem hasUniformDerivBounds_clm_apply [Fact UniformDerivBoundsClosedUnderAlgebra] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E}
    {w : ι → ℝ} {g : ι → E → A} (hg : HasUniformDerivBounds k S w g) (L : A →L[ℝ] B) : HasUniformDerivBounds k S w (fun i x => L (g i x)) := by
  have h0 := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  unfold UniformDerivBoundsClosedUnderAlgebra at h0
  exact (@h0 ι E A B B _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.1 g L hg

theorem hasUniformDerivBounds_comp [Fact UniformDerivBoundsClosedUnderComp] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ}
    {S : ι → Set E} {w : ι → ℝ} (S' : ι → Set A) (F : ι → A → B) (h : ι → E → A)
    (hF : HasUniformDerivBounds (k + 1) S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hd : HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i))) : HasUniformDerivBounds (k + 1) S w (fun i => F i ∘ h i) := by
  have h0 := @Fact.out UniformDerivBoundsClosedUnderComp _
  unfold UniformDerivBoundsClosedUnderComp at h0
  exact (@h0 ι E A B _ _ _ _ _ _ k S w).1 S' F h hF hm hs hd

end

theorem isSmoothNear_comp {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {F : A → B} {u : E → A} {x : E}
    (hF : IsSmoothNear F (u x)) (hu : ContDiff ℝ ∞ u) : IsSmoothNear (F ∘ u) x := by
  have : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F (u y) := hu.continuous.continuousAt.eventually hF
  filter_upwards [this] with y hy
  exact hy.comp y hu.contDiffAt

theorem isSmoothNear_twoLogCosecantProfile [Fact TwoLogCosecantProfileProperties] {τ a : ℝ} (h0 : 0 < a) (h1 : |τ * a| < 1) : IsSmoothNear (twoLogCosecantProfile τ) a := by
  have hs := (Fact.out : TwoLogCosecantProfileProperties).contDiffOn
  have ho : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ |q.1 * q.2| < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_abs.comp (continuous_fst.mul continuous_snd)) continuous_const)
  have hc : Continuous fun s : ℝ => ((τ, s) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have hU : IsOpen ((fun s : ℝ => ((τ, s) : ℝ × ℝ)) ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ |q.1 * q.2| < 1}) :=
    ho.preimage hc
  filter_upwards [hU.mem_nhds (show a ∈ _ from ⟨h0, h1⟩)] with s hs'
  have := (hs.contDiffAt (ho.mem_nhds hs')).comp s
    ((contDiff_const.prodMk contDiff_id).contDiffAt (x := s))
  exact this

theorem traceSecondDeriv_comp_affine_re [Fact TraceSecondDerivRules] (F : ℝ → ℝ) (α β : ℝ) (z : ℂ) (hF : IsSmoothNear F (α + β * z.re)) :
    traceSecondDeriv (fun y => F (α + β * y.re)) z = deriv (deriv F) (α + β * z.re) * β ^ 2 := by
  have L := (Fact.out : TraceSecondDerivRules)
  have hre : IsSmoothNear (fun y : ℂ => y.re) z := isSmoothNear_of_contDiff reCLM.contDiff z
  have hlin : ContDiff ℝ ∞ fun s : ℝ => α + β * s := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd : deriv (fun s : ℝ => α + β * s) = fun _ => β := by
    funext s; simp
  have h1 := L.traceSecondDeriv_comp (F := fun s : ℝ => α + β * s) hre (isSmoothNear_of_contDiff hlin _)
  rw [hd] at h1
  simp only [deriv_const', (L.traceSecondDeriv_re z).1, (L.traceSecondDeriv_re z).2, mul_zero, zero_mul, add_zero, mul_one] at h1
  have hu : IsSmoothNear (fun y : ℂ => α + β * y.re) z := isSmoothNear_of_contDiff (hlin.comp reCLM.contDiff) z
  have h2 := L.traceSecondDeriv_comp (F := F) hu hF
  rw [h2.1, h1.1, h1.2]
  ring

end MonopoleEquations.EndRegionCharts
