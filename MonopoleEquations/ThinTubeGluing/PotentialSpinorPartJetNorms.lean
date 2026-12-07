import MonopoleEquations.ThinTubeGluing.SeedSliceProperties
import MonopoleEquations.RadialAndCylinderGauges.FrameChangeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_clm_comp_le_of_norm_le (T : A →L[ℝ] B) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) {f : RealFourSpace → A} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) (k : ℕ) : jetNormSq k (fun y => T (f y)) x ≤ jetNormSq k f x := by
  have hT1 : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun a => by simpa using hT a
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  unfold jetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have e : iteratedFDeriv ℝ j (fun y => T (f y)) x = T.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) :=
    T.iteratedFDeriv_comp_left hfx (by exact_mod_cast le_top)
  rw [e]
  have h1 := T.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ j f x)
  have h2 : ‖T‖ * ‖iteratedFDeriv ℝ j f x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hT1
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
end

theorem potentialPart_eq_orthogonalSumFst (v : RealFourSpace → FieldSpace) : potentialPart v = fun x => orthogonalSumFst _ _ (v x) := rfl
theorem spinorPart_eq_orthogonalSumSnd (v : RealFourSpace → FieldSpace) : spinorPart v = fun x => orthogonalSumSnd _ _ (v x) := rfl

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (w : FieldSpace) :
    (fieldSymmetryAction k w).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w.fst := by
  simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (w : FieldSpace) : (fieldSymmetryAction k w).snd = bifundamentalDoubletFirstRep.positiveAction k w.snd := by
  simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

theorem integralJetNormSq_spinorPart_le_mixed (K : Set RealFourSpace) (k : ℕ) (v : RealFourSpace → FieldSpace) : integralJetNormSq K (k + 1) (spinorPart v) ≤ mixedIntegralJetNormSq K k v := by
  unfold mixedIntegralJetNormSq; linarith [NonlinearCompositionEstimate.integralJetNormSq_nonneg K k (potentialPart v)]

theorem mixedIntegralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (v : RealFourSpace → FieldSpace) : 0 ≤ mixedIntegralJetNormSq K k v :=
  add_nonneg (NonlinearCompositionEstimate.integralJetNormSq_nonneg _ _ _) (NonlinearCompositionEstimate.integralJetNormSq_nonneg _ _ _)

theorem integralJetNormSq_le_of_jetNormSq_le {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) {g : RealFourSpace → W'} {j k : ℕ}
    (h : ∀ x ∈ U, jetNormSq j g x ≤ jetNormSq k f x) : integralJetNormSq K j g ≤ integralJetNormSq K k f :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => NonlinearCompositionEstimate.jetNormSq_nonneg j g x)
    (NonlinearCompositionEstimate.integrableOn_jetNormSq hK hU hKU k hf)
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx => h x (hKU hx))

theorem jetNormSq_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {j k : ℕ} (hjk : j ≤ k) (f : RealFourSpace → W)
    (x : RealFourSpace) : jetNormSq j f x ≤ jetNormSq k f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hjk)) fun _ _ _ => sq_nonneg _

theorem norm_orthogonalSumFst_le (w : FieldSpace) : ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace w‖ ≤ ‖w‖ := WithLp.norm_fst_le (x := w)
theorem norm_orthogonalSumSnd_le (w : FieldSpace) : ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace w‖ ≤ ‖w‖ := WithLp.norm_snd_le (x := w)

theorem mixedIntegralJetNormSq_le_two_mul_integralJetNormSq [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (k : ℕ)
    {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) : mixedIntegralJetNormSq K k v ≤ 2 * integralJetNormSq K (k + 1) v := by
  unfold mixedIntegralJetNormSq
  have h1 : integralJetNormSq K k (potentialPart v) ≤ integralJetNormSq K (k + 1) v := integralJetNormSq_le_of_jetNormSq_le hK hU hKU hv fun x hx =>
    (jetNormSq_mono (Nat.le_succ k) _ x).trans (jetNormSq_clm_comp_le_of_norm_le _ norm_orthogonalSumFst_le hU hv hx (k + 1))
  have h2 : integralJetNormSq K (k + 1) (spinorPart v) ≤ integralJetNormSq K (k + 1) v := integralJetNormSq_le_of_jetNormSq_le hK hU hKU hv fun x hx =>
    jetNormSq_clm_comp_le_of_norm_le _ norm_orthogonalSumSnd_le hU hv hx (k + 1)
  linarith

theorem potentialPart_add (v w : RealFourSpace → FieldSpace) : potentialPart (v + w) = potentialPart v + potentialPart w := rfl
theorem spinorPart_add (v w : RealFourSpace → FieldSpace) : spinorPart (v + w) = spinorPart v + spinorPart w := rfl

theorem contDiffOn_potentialPart {U : Set RealFourSpace} {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (potentialPart v) U :=
  (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv
theorem contDiffOn_spinorPart {U : Set RealFourSpace} {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (spinorPart v) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv

theorem mixedIntegralJetNormSq_add_le [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (k : ℕ)
    {v w : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
    mixedIntegralJetNormSq K k (v + w) ≤ 2 * mixedIntegralJetNormSq K k v + 2 * mixedIntegralJetNormSq K k w := by
  have J := (Fact.out : LocalJetEstimates)
  have hA := (J (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) K U k hK hU hKU).2.2.2.2 _ _ (contDiffOn_potentialPart hv) (contDiffOn_potentialPart hw)
  have hΦ := (J MatterSpace MatterSpace MatterSpace K U (k + 1) hK hU hKU).2.2.2.2 _ _ (contDiffOn_spinorPart hv) (contDiffOn_spinorPart hw)
  unfold mixedIntegralJetNormSq; rw [potentialPart_add, spinorPart_add]
  linarith [hA.2.2.1, hΦ.2.2.1]

def tensorPartAction (k : SpinGaugeMonoid 2 2) : CotangentTensor GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra := pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)

theorem norm_fieldSymmetryAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : FieldSpace) : ‖fieldSymmetryAction k w‖ = ‖w‖ :=
  (((Fact.out : FrameChangeActionProperties).1 k 1 hk (one_mem _)).2.2.2.1) w

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (α : ℝ) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α h hh

theorem sq_norm_eq_sq_norm_fst_add_sq_norm_snd (w : FieldSpace) : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w

theorem norm_tensorPartAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (a : CotangentTensor GaugeAlgebra) : ‖tensorPartAction k a‖ = ‖a‖ := by
  have h := norm_fieldSymmetryAction_of_mem_unitary hk (WithLp.toLp 2 (a, (0 : MatterSpace)))
  have h1 := sq_norm_eq_sq_norm_fst_add_sq_norm_snd (fieldSymmetryAction k (WithLp.toLp 2 (a, (0 : MatterSpace))))
  have h2 := sq_norm_eq_sq_norm_fst_add_sq_norm_snd (WithLp.toLp 2 (a, (0 : MatterSpace)))
  rw [fieldSymmetryAction_fst, fieldSymmetryAction_snd] at h1
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, norm_zero] at h1 h2
  rw [h] at h1
  have : ‖tensorPartAction k a‖ ^ 2 = ‖a‖ ^ 2 := by rw [tensorPartAction]; linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem norm_positiveAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (u : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.positiveAction k u‖ = ‖u‖ := by
  have h := norm_fieldSymmetryAction_of_mem_unitary hk (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), u))
  have h1 := sq_norm_eq_sq_norm_fst_add_sq_norm_snd (fieldSymmetryAction k (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), u)))
  have h2 := sq_norm_eq_sq_norm_fst_add_sq_norm_snd (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), u))
  rw [fieldSymmetryAction_fst, fieldSymmetryAction_snd] at h1
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, norm_zero] at h1 h2
  rw [h] at h1
  have : ‖bifundamentalDoubletFirstRep.positiveAction k u‖ ^ 2 = ‖u‖ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem potentialPart_equivariant_of_isDeckEquivariantField {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {v : RealFourSpace → FieldSpace} (he : IsDeckEquivariantField L ρ h v) :
    ∀ x ∈ tube ρ, potentialPart v x = tensorPartAction (rotationLift thirdTurnAngle h) (potentialPart v (L.screwMotion x)) ∧ potentialPart v x = potentialPart v (L.translation x) := fun x hx => by
  refine ⟨?_, ?_⟩
  · show (v x).fst = _; rw [(he x hx).1, fieldSymmetryAction_fst]; rfl
  · show (v x).fst = (v (L.translation x)).fst; rw [← (he x hx).2]

theorem spinorPart_equivariant_of_isDeckEquivariantField {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {v : RealFourSpace → FieldSpace} (he : IsDeckEquivariantField L ρ h v) :
    ∀ x ∈ tube ρ, spinorPart v x = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) (spinorPart v (L.screwMotion x)) ∧ spinorPart v x = spinorPart v (L.translation x) := fun x hx => by
  refine ⟨?_, ?_⟩
  · show (v x).snd = _; rw [(he x hx).1, fieldSymmetryAction_snd]; rfl
  · show (v x).snd = (v (L.translation x)).snd; rw [← (he x hx).2]

theorem box_norms_le_of_isDeckEquivariantField [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {v : RealFourSpace → FieldSpace}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hv : ContDiffOn ℝ ∞ v (tube ρ)) (he : IsDeckEquivariantField L ρ h v) (hm : L.mesh ≤ 1 / 10)
    {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (k : ℕ) :
    mixedIntegralJetNormSq (box a ρ₂) k v ≤ 100 * mixedIntegralJetNormSq (box 1 ρ₂) k v ∧
      integralJetNormSq (box a ρ₂) (k + 1) (spinorPart v) ≤ 100 * integralJetNormSq (box 1 ρ₂) (k + 1) (spinorPart v) := by
  have hk := rotationLift_mem_unitary hh thirdTurnAngle
  have P := (Fact.out : EquivariantJetBoxComparison)
  have hA := (P (CotangentTensor GaugeAlgebra) L ρ (tensorPartAction (rotationLift thirdTurnAngle h)) (potentialPart v) (norm_tensorPartAction_of_mem_unitary hk) (contDiffOn_potentialPart hv) (potentialPart_equivariant_of_isDeckEquivariantField he) k).2.2.1 hm
    0 ρ₂ a hρ ha1 ha4
  have hΦ := (P MatterSpace L ρ (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h)) (spinorPart v) (norm_positiveAction_of_mem_unitary hk) (contDiffOn_spinorPart hv) (spinorPart_equivariant_of_isDeckEquivariantField he) (k + 1)).2.2.1
    hm 0 ρ₂ a hρ ha1 ha4
  refine ⟨?_, hΦ.2⟩
  unfold mixedIntegralJetNormSq; linarith [hA.2, hΦ.2]

theorem integralJetNormSq_box_le_of_isDeckEquivariantGaugeAlgebra [Fact EquivariantJetBoxComparison] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {ξ : RealFourSpace → GaugeAlgebra}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hξ : ContDiffOn ℝ ∞ ξ (tube ρ)) (he : IsDeckEquivariantGaugeAlgebra L ρ h ξ) (hm : L.mesh ≤ 1 / 10)
    {ρ₂ a : ℝ} (hρ : ρ₂ < ρ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (k : ℕ) :
    integralJetNormSq (box a ρ₂) k ξ ≤ 100 * integralJetNormSq (box 1 ρ₂) k ξ :=
  (((Fact.out : EquivariantJetBoxComparison) GaugeAlgebra L ρ (InfinitesimalGaugeAlgebra.adjointAction h) ξ (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hh) hξ he k).2.2.1 hm 0 ρ₂ a hρ ha1 ha4).2

theorem tube_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : tube ρ ⊆ tube ρ' := fun x hx => lt_of_lt_of_le hx h

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h ρ).1

theorem compactNesting_box [Fact CoverCoordinateDeckProperties] {a ρ a' ρ' ρ'' : ℝ} (h1 : a < a') (h2 : ρ < ρ') (h3 : ρ' < ρ'') :
    CompactNesting (box a ρ) (box a' ρ') (tube ρ'') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h a ρ).2.2 a' ρ' ρ'' h1 h2 h3

theorem isCompact_box [Fact CoverCoordinateDeckProperties] (a ρ : ℝ) : IsCompact (box a ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h a ρ).1

theorem box_subset_tube {a ρ ρ' : ℝ} (h : ρ < ρ') : box a ρ ⊆ tube ρ' := fun x hx => lt_of_le_of_lt hx.2.2 h

theorem abs_le_mesh_of_mem_fundamentalCell [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h L).2.2.2.2.2.2.2.2.2

theorem sq_norm_le_jetNormSq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) :
    ‖f x‖ ^ 2 ≤ jetNormSq k f x := by
  have h := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.succ_pos k))
  simp only [norm_iteratedFDeriv_zero] at h
  exact h

theorem sq_norm_le_integralJetNormSq_of_equivariant [Fact FlatPointwiseJetBound] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (L : DeckLattice) (ρ : ℝ) (κ : W →L[ℝ] W) (f : RealFourSpace → W),
    (∀ w, ‖κ w‖ = ‖w‖) → ContDiffOn ℝ ∞ f (tube ρ) → (∀ x ∈ tube ρ, f x = κ (f (L.screwMotion x)) ∧ f x = f (L.translation x)) →
    R + 9 / 2 < ρ → L.mesh ≤ 1 / 10 → ∀ x ∈ tube (R + 15 / 4), ‖f x‖ ^ 2 ≤ C * integralJetNormSq (box 1 (R + 4)) 9 f := by
  obtain ⟨C₀, hC₀⟩ := (Fact.out : FlatPointwiseJetBound) W (box 1 (R + 15 / 4)) (box 2 (R + 4)) (tube (R + 9 / 2)) 5
    (compactNesting_box (by norm_num) (by linarith) (by linarith))
  refine ⟨100 * max C₀ 0, by positivity, fun L ρ κ f hκ hf he hρ hm x hx => ?_⟩
  have hP := (Fact.out : EquivariantJetBoxComparison) W L ρ κ f hκ hf he 9
  have hxρ : x ∈ tube ρ := tube_mono (by linarith) hx
  obtain ⟨y, hy, hsy, huy⟩ := hP.2.2.2 _ (hP.2.1 0) x hxρ
  simp only [norm_iteratedFDeriv_zero] at huy
  have hyK : y ∈ box 1 (R + 15 / 4) := by
    have := abs_le_mesh_of_mem_fundamentalCell L y hy
    refine ⟨by linarith [this.1], by linarith [this.2], ?_⟩
    rw [hsy]; exact le_of_lt hx
  have h1 := hC₀ f (hf.mono (tube_mono (by linarith))) y hyK
  have h2 := (hP.2.2.1 hm 0 (R + 4) 2 (by linarith) (by norm_num) (by norm_num)).2
  have hfn := NonlinearCompositionEstimate.integralJetNormSq_nonneg (box 2 (R + 4)) 9 f
  have h3 : C₀ * integralJetNormSq (box 2 (R + 4)) 9 f ≤ max C₀ 0 * integralJetNormSq (box 2 (R + 4)) 9 f :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hfn
  have h4 : max C₀ 0 * integralJetNormSq (box 2 (R + 4)) 9 f ≤ max C₀ 0 * (100 * integralJetNormSq (box 1 (R + 4)) 9 f) :=
    mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  rw [← huy]
  nlinarith [sq_norm_le_jetNormSq 5 f y]

theorem mixedIntegralJetNormSq_mono_set [Fact LocalJetEstimates] {L K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hLK : L ⊆ K) (k : ℕ) {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) : mixedIntegralJetNormSq L k v ≤ mixedIntegralJetNormSq K k v := by
  unfold mixedIntegralJetNormSq
  linarith [NonlinearCompositionEstimate.integralJetNormSq_mono_set hK hU hKU hLK k (contDiffOn_potentialPart hv),
    NonlinearCompositionEstimate.integralJetNormSq_mono_set hK hU hKU hLK (k + 1) (contDiffOn_spinorPart hv)]

theorem complexCoord_ne_zero [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (h : 0 < threeHalvesRadius x) : planeComplexCoord x ≠ 0 := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  intro h0
  have := (h6 x).1
  rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at this
  linarith

theorem box_mono {a a' ρ ρ' : ℝ} (ha : a ≤ a') (hρ : ρ ≤ ρ') : box a ρ ⊆ box a' ρ' := fun x hx => by
  simp only [box, mem_setOf_eq] at hx ⊢
  exact ⟨hx.1.trans ha, hx.2.1.trans ha, hx.2.2.trans hρ⟩

theorem isDeckEquivariantField_add {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c v : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ h c) (hv : IsDeckEquivariantField L ρ h v) :
    IsDeckEquivariantField L ρ h (c + v) := fun x hx => by
  simp only [Pi.add_apply]
  rw [(hc x hx).1, (hv x hx).1, ← map_add, ← (hc x hx).2, ← (hv x hx).2]
  refine ⟨rfl, ?_⟩
  rw [(hc x hx).1, (hv x hx).1, map_add]

theorem isDeckEquivariantField_sub {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c v : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ h c) (hv : IsDeckEquivariantField L ρ h v) :
    IsDeckEquivariantField L ρ h (c - v) := fun x hx => by
  simp only [Pi.sub_apply]
  refine ⟨by rw [(hc x hx).1, (hv x hx).1, ← map_sub], by rw [(hc x hx).2, (hv x hx).2]⟩

theorem jetNormLeOn_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K K' : Set RealFourSpace} {k k' : ℕ} {θ θ' : ℝ}
    {f : RealFourSpace → W} (h : JetNormLeOn K k θ f) (hK : K' ⊆ K) (hk : k' ≤ k) (hθ : θ ≤ θ') : JetNormLeOn K' k' θ' f :=
  fun x hx j hj => (h x (hK hx) j (hj.trans hk)).trans hθ

end TruncatedGaugeCorrection
end MonopoleEquations
