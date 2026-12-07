import MonopoleEquations.ThinTubeGluing.IteratedDerivativeJetBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← Real.sqrt_sq ha, h, Real.sqrt_sq hb]

theorem equationQuadraticPart_add_right (u w1 w2 : FieldSpace) : bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u (w1 + w2) = bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u w1 + bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u w2 := by
  refine withLp_prod_ext ?_ ?_
  · simp only [QuaternionicRepresentation.equationQuadraticPart, QuaternionicRepresentation.scaledMomentMap, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.ofLp_add,
      Pi.add_apply, map_add]
    simp only [← Pi.add_def, WithLp.toLp_add, map_add, smul_add]
    abel
  · simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_snd, map_add, Finset.sum_add_distrib]

theorem equationQuadraticPart_add_left (u w1 w2 : FieldSpace) : bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (w1 + w2) u = bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings w1 u + bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings w2 u := by
  refine withLp_prod_ext ?_ ?_
  · simp only [QuaternionicRepresentation.equationQuadraticPart, QuaternionicRepresentation.scaledMomentMap, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.ofLp_add,
      Pi.add_apply, map_add, ContinuousLinearMap.add_apply]
    simp only [← Pi.add_def, WithLp.toLp_add, map_add, smul_add]
    abel
  · simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_snd, WithLp.ofLp_add, Pi.add_apply,
      map_add, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]

theorem equationQuadraticPart_smul_right (c : ℝ) (u w : FieldSpace) : bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u (c • w) = c • bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u w := by
  refine withLp_prod_ext ?_ ?_
  · simp only [QuaternionicRepresentation.equationQuadraticPart, QuaternionicRepresentation.scaledMomentMap, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.ofLp_smul,
      Pi.smul_apply, map_smul]
    simp only [← Pi.smul_def, WithLp.toLp_smul, map_smul, smul_sub]
    rw [smul_comm]
  · simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_snd, map_smul, Finset.smul_sum]

theorem equationQuadraticPart_smul_left (c : ℝ) (u w : FieldSpace) : bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (c • w) u = c • bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings w u := by
  refine withLp_prod_ext ?_ ?_
  · simp only [QuaternionicRepresentation.equationQuadraticPart, QuaternionicRepresentation.scaledMomentMap, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.ofLp_smul,
      Pi.smul_apply, map_smul, ContinuousLinearMap.smul_apply]
    simp only [← Pi.smul_def, WithLp.toLp_smul, map_smul, smul_sub]
    rw [smul_comm]
  · simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_snd, WithLp.ofLp_smul, Pi.smul_apply,
      map_smul, ContinuousLinearMap.smul_apply, Finset.smul_sum]

def quadraticPartBilinear : FieldSpace →ₗ[ℝ] FieldSpace →ₗ[ℝ] EquationSpace :=
  LinearMap.mk₂ ℝ (bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings) (fun a b c => equationQuadraticPart_add_left c a b) (fun c a b => equationQuadraticPart_smul_left c b a) equationQuadraticPart_add_right equationQuadraticPart_smul_right

instance instContinuousSMulFieldSpace : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
instance instContinuousSMulEquationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul

def quadraticPartToCLM : FieldSpace →ₗ[ℝ] FieldSpace →L[ℝ] EquationSpace where
  toFun u := LinearMap.toContinuousLinearMap (quadraticPartBilinear u)
  map_add' a b := by ext w; simp [map_add]
  map_smul' c a := by ext w; simp [map_smul]

def quadraticPartCLM : FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace := LinearMap.toContinuousLinearMap quadraticPartToCLM

@[simp] theorem quadraticPartCLM_apply (u w : FieldSpace) : quadraticPartCLM u w = bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings u w := rfl

def equationInclusion : EquationSpace →L[ℝ] DeformationTarget := orthogonalSumProd (orthogonalSumProd (0 : EquationSpace →L[ℝ] GaugeAlgebra) (orthogonalSumFst (SelfDualTensor GaugeAlgebra) MatterSpace)) (orthogonalSumSnd (SelfDualTensor GaugeAlgebra) MatterSpace)

theorem norm_equationInclusion_apply (w : EquationSpace) : ‖equationInclusion w‖ = ‖w‖ := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (equationInclusion w)
  have h2 := WithLp.prod_norm_sq_eq_of_L2 w
  have h3 := WithLp.prod_norm_sq_eq_of_L2 (equationInclusion w).fst
  have e1 : (equationInclusion w).fst.fst = 0 := rfl
  have e2 : (equationInclusion w).fst.snd = w.fst := rfl
  have e3 : (equationInclusion w).snd = w.snd := rfl
  rw [e1, e2, norm_zero] at h3
  rw [e3] at h1
  exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by nlinarith)

theorem norm_equationInclusion_le_one : ‖equationInclusion‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [norm_equationInclusion_apply, one_mul]

def connectionInclusion : CotangentTensor GaugeAlgebra →L[ℝ] FieldSpace := orthogonalSumProd (ContinuousLinearMap.id ℝ _) 0
def matterInclusion : MatterSpace →L[ℝ] FieldSpace := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ _)

theorem norm_orthogonalSumFst_le_one {α β : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] [NormedAddCommGroup β]
    [InnerProductSpace ℝ β] : ‖orthogonalSumFst α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact WithLp.norm_fst_le (x := w)

theorem norm_orthogonalSumSnd_le_one {α β : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] [NormedAddCommGroup β]
    [InnerProductSpace ℝ β] : ‖orthogonalSumSnd α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact WithLp.norm_snd_le (x := w)

theorem norm_connectionInclusion_apply (a : CotangentTensor GaugeAlgebra) : ‖connectionInclusion a‖ = ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (connectionInclusion a)
  have e1 : (connectionInclusion a).fst = a := rfl
  have e2 : (connectionInclusion a).snd = 0 := rfl
  rw [e1, e2, norm_zero] at h
  exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by nlinarith)

theorem norm_matterInclusion_apply (a : MatterSpace) : ‖matterInclusion a‖ = ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (matterInclusion a)
  have e1 : (matterInclusion a).fst = 0 := rfl
  have e2 : (matterInclusion a).snd = a := rfl
  rw [e1, e2, norm_zero] at h
  exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) (by nlinarith)

theorem norm_connectionInclusion_le_one : ‖connectionInclusion‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [norm_connectionInclusion_apply, one_mul]
theorem norm_matterInclusion_le_one : ‖matterInclusion‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [norm_matterInclusion_apply, one_mul]

theorem eq_connectionInclusion_fst_add_matterInclusion_snd (w : FieldSpace) : w = connectionInclusion w.fst + matterInclusion w.snd := by
  refine withLp_prod_ext ?_ ?_
  · show w.fst = w.fst + 0; rw [add_zero]
  · show w.snd = 0 + w.snd; rw [zero_add]

theorem potentialPart_eq (v : RealFourSpace → FieldSpace) : potentialPart v = fun x => orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (v x) := rfl
theorem spinorPart_eq (v : RealFourSpace → FieldSpace) : spinorPart v = fun x => orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (v x) := rfl

end MonopoleEquations.UnitaryPerturbationJetBounds

namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [hC : Fact CoverCoordinateDeckProperties]
include hC

theorem isOpen_tube (ρ : ℝ) : IsOpen (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hC.out; exact (h11 ρ).1
theorem isCompact_and_convex_and_compactNesting_box (a ρ : ℝ) : IsCompact (box a ρ) ∧ Convex ℝ (box a ρ) ∧ ∀ a' ρ' ρ'', a < a' → ρ < ρ' →
    ρ' < ρ'' → CompactNesting (box a ρ) (box a' ρ') (tube ρ'') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := hC.out; exact h12 a ρ
theorem isCompact_and_compactNesting_annularBox (a ρ₁ ρ₂ : ℝ) : IsCompact (annularBox a ρ₁ ρ₂) ∧ ∀ a' ρ₁' ρ₂' U, a < a' → ρ₁' < ρ₁ →
    ρ₂ < ρ₂' → IsOpen U → annularBox a' ρ₁' ρ₂' ⊆ U → CompactNesting (annularBox a ρ₁ ρ₂) (annularBox a' ρ₁' ρ₂') U := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := hC.out; exact h13 a ρ₁ ρ₂
theorem continuous_threeHalvesRadius : Continuous threeHalvesRadius := by
  obtain ⟨-, -, -, h4, -⟩ := hC.out; exact h4
theorem isSmoothOn_univ_orthonormalFrame : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := by
  obtain ⟨h1, -⟩ := hC.out; exact h1
theorem volumeDensity_complexCoord_pos (x : RealFourSpace) : 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, h2, -⟩ := hC.out; exact (h2 x).2
theorem continuous_volumeDensity_complexCoord : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, h3, -⟩ := hC.out; exact h3
theorem threeHalvesRadius_nonneg (x : RealFourSpace) : 0 ≤ threeHalvesRadius x := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := hC.out; exact (h6 x).2.1
theorem deckLattice_area_pos_and_mesh_pos (L : DeckLattice) : 0 < L.area ∧ 0 < L.mesh := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := hC.out
  exact ⟨(h16 L).1, (h16 L).2.1⟩
theorem isCompact_box (a ρ : ℝ) : IsCompact (box a ρ) := (isCompact_and_convex_and_compactNesting_box a ρ).1
theorem isCompact_annularBox (a ρ₁ ρ₂ : ℝ) : IsCompact (annularBox a ρ₁ ρ₂) := (isCompact_and_compactNesting_annularBox a ρ₁ ρ₂).1
theorem isSmoothOn_orthonormalFrame_of_isOpen (U : Set RealFourSpace) (hU : IsOpen U) : branchedCoverMetric.orthonormalFrame.IsSmoothOn U :=
  ⟨hU, isSmoothOn_univ_orthonormalFrame.contDiffOn.mono (subset_univ _), fun x _ => isSmoothOn_univ_orthonormalFrame.isInvertible x (mem_univ x)⟩
theorem isOpen_farAnnulus (R : ℝ) : IsOpen (farAnnulus R) :=
  (isOpen_lt continuous_const continuous_threeHalvesRadius).inter (isOpen_lt continuous_threeHalvesRadius continuous_const)
end

theorem box_subset_tube_of_lt {a ρ ρ' : ℝ} (h : ρ < ρ') : box a ρ ⊆ tube ρ' := fun x hx => by
  simp only [box, tube, mem_setOf_eq] at hx ⊢; linarith [hx.2.2]
theorem box_mono {a a' ρ ρ' : ℝ} (ha : a ≤ a') (hρ : ρ ≤ ρ') : box a ρ ⊆ box a' ρ' := fun x hx => by
  simp only [box, mem_setOf_eq] at hx ⊢; exact ⟨hx.1.trans ha, hx.2.1.trans ha, hx.2.2.trans hρ⟩
theorem annularBox_subset_box {a ρ₁ ρ₂ : ℝ} : annularBox a ρ₁ ρ₂ ⊆ box a ρ₂ := fun x hx => by
  simp only [box, annularBox, mem_setOf_eq] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
theorem annularBox_mono {a a' ρ₁ ρ₁' ρ₂ ρ₂' : ℝ} (ha : a ≤ a') (h1 : ρ₁' ≤ ρ₁) (h2 : ρ₂ ≤ ρ₂') :
    annularBox a ρ₁ ρ₂ ⊆ annularBox a' ρ₁' ρ₂' := fun x hx => by
  simp only [annularBox, mem_setOf_eq] at hx ⊢
  exact ⟨hx.1.trans ha, hx.2.1.trans ha, h1.trans hx.2.2.1, hx.2.2.2.trans h2⟩
theorem annularBox_subset_farAnnulus {a ρ₁ ρ₂ R : ℝ} (h1 : R + 2 < ρ₁) (h2 : ρ₂ < R + 6) : annularBox a ρ₁ ρ₂ ⊆ farAnnulus R :=
  fun x hx => by
  simp only [annularBox, farAnnulus, mem_setOf_eq] at hx ⊢; constructor <;> linarith [hx.2.2.1, hx.2.2.2]
theorem farAnnulus_subset_tube (R : ℝ) : farAnnulus R ⊆ tube (R + 6) := fun x hx => by
  simp only [farAnnulus, tube, mem_setOf_eq] at hx ⊢; exact hx.2
theorem tube_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : tube ρ ⊆ tube ρ' := fun x hx => by
  simp only [tube, mem_setOf_eq] at hx ⊢; linarith
theorem box_subset_box_union_annularBox {a ρ₁ ρ₂ ρ₃ : ℝ} (h : ρ₁ ≤ ρ₂) : box a ρ₃ ⊆ box a ρ₂ ∪ annularBox a ρ₁ ρ₃ := fun x hx => by
  simp only [box, annularBox, mem_union, mem_setOf_eq] at hx ⊢
  by_cases hs : threeHalvesRadius x ≤ ρ₂
  · exact Or.inl ⟨hx.1, hx.2.1, hs⟩
  · exact Or.inr ⟨hx.1, hx.2.1, by linarith, hx.2.2⟩

structure IsSmallUnitaryPerturbation (y : Fin 4 → ℝ) (δ R : ℝ) (z : ℂ → FieldSpace) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (ε : ℝ) (L : DeckLattice) (ρ : ℝ)
    (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (κ : ℝ) (ξ : RealFourSpace → GaugeAlgebra) : Prop where
  isExactZeroNearModel : IsExactZeroNearModel y δ R ε z N₀ L ρ e N c
  isUnitaryPerturbedZero : IsUnitaryPerturbedZero y δ R L ρ e N c v
  mixedIntegralJetNormSq_le : mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε
  jetNormLeOn : JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε v
  sliceParam_le : κ ≤ ε
  isBalancedSliceCorrection : IsBalancedSliceCorrection y R κ L ρ e c v ξ

theorem isCloseToModel_mono {k : ℕ} {θ θ' J : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (h : IsCloseToModel k θ J N₀ L e N) (hθ : θ ≤ θ') : IsCloseToModel k θ' J N₀ L e N :=
  ⟨h.mesh_le.trans hθ, fun x hx j hj => (h.norm_iteratedFDeriv_frame_sub_le x hx j hj).trans hθ, fun x hx v j hj => (h.norm_iteratedFDeriv_rhs_sub_le x hx v j hj).trans hθ⟩
theorem isCloseToModel_of_le_order {k k' : ℕ} {θ J : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (h : IsCloseToModel k θ J N₀ L e N) (hk : k' ≤ k) : IsCloseToModel k' θ J N₀ L e N :=
  ⟨h.mesh_le, fun x hx j hj => h.norm_iteratedFDeriv_frame_sub_le x hx j (hj.trans hk), fun x hx v j hj => h.norm_iteratedFDeriv_rhs_sub_le x hx v j (hj.trans hk)⟩
theorem jetNormLeOn_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set RealFourSpace} {k k' : ℕ} {θ θ' : ℝ}
    {f : RealFourSpace → W} (h : JetNormLeOn K k θ f) (hk : k' ≤ k) (hθ : θ ≤ θ') : JetNormLeOn K k' θ' f :=
  fun x hx j hj => (h x hx j (hj.trans hk)).trans hθ

theorem isExactZeroNearModel_mono {y δ R θ θ' z N₀ L ρ e N c} (h : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c) (hθ : θ ≤ θ') :
    IsExactZeroNearModel y δ R θ' z N₀ L ρ e N c :=
  ⟨h.isTubeBackground, h.frame_isSmoothOn, h.add_six_lt_radius, isCloseToModel_mono h.isCloseToModel hθ, h.solvesOn, h.isDeckEquivariantField, jetNormLeOn_mono h.jetNormLeOn_sub_pullback le_rfl hθ, h.isUnitaryGauge⟩

theorem IsSmallUnitaryPerturbation.mono {y δ R z N₀ ε ε' L ρ e N c v κ ξ} (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ)
    (hε : ε ≤ ε') : IsSmallUnitaryPerturbation y δ R z N₀ ε' L ρ e N c v κ ξ :=
  ⟨isExactZeroNearModel_mono h.isExactZeroNearModel hε, h.isUnitaryPerturbedZero, h.mixedIntegralJetNormSq_le.trans hε, jetNormLeOn_mono h.jetNormLeOn le_rfl hε, h.sliceParam_le.trans hε, h.isBalancedSliceCorrection⟩

section
variable {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {ε : ℝ} {L : DeckLattice} {ρ : ℝ}
  {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra}

theorem IsSmallUnitaryPerturbation.contDiffOn_exactZero (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : ContDiffOn ℝ ∞ c (tube ρ) := h.isExactZeroNearModel.solvesOn.1
theorem IsSmallUnitaryPerturbation.contDiffOn_perturbation (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : ContDiffOn ℝ ∞ v (tube ρ) :=
  (h.isUnitaryPerturbedZero.solvesOn_add.1.sub h.isExactZeroNearModel.solvesOn.1).congr fun x _ => by simp
theorem IsSmallUnitaryPerturbation.add_six_lt_radius (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : R + 6 < ρ := h.isExactZeroNearModel.add_six_lt_radius
theorem IsSmallUnitaryPerturbation.mesh_le (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : L.mesh ≤ ε := h.isExactZeroNearModel.isCloseToModel.mesh_le

end
end MonopoleEquations.UnitaryPerturbationJetBounds
