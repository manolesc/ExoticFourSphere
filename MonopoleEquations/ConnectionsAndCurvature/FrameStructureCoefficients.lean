import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FrameVectorFieldBracket
theorem minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top
theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))
theorem det_eq_sum_perm (e : Frame) (x : RealFourSpace) :
    (e x).det = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, e.basisVector i x (σ i) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_apply]
  simp [LinearMap.toMatrix_apply, Frame.basisVector, Units.smul_def, zsmul_eq_mul]
end FrameVectorFieldBracket
open FrameVectorFieldBracket
namespace Frame
variable {A A' A'' W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U U' : Set RealFourSpace} {x : RealFourSpace}

theorem IsSmoothOn.contDiffOn_structureCoeff (h : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.structureCoeff i j k) U := by
  have hb : ContDiffOn ℝ ∞ (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j)) U := fun y hy =>
    ((h.contDiffAt (h.contDiffOn_basisVector i) hy).lieBracket_vectorField (h.contDiffAt (h.contDiffOn_basisVector j) hy)
      infty_add_one_le).contDiffWithinAt
  exact (contDiffOn_piLp_iff.mp (h.contDiffOn_coframe.clm_apply hb)) k
theorem IsSmoothOn.contDiffOn_connectionCoeff (h : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.connectionCoeff i j k) U :=
  (((h.contDiffOn_structureCoeff i j k).sub (h.contDiffOn_structureCoeff i k j)).sub (h.contDiffOn_structureCoeff j k i)).div_const 2
theorem IsSmoothOn.det_ne_zero (h : e.IsSmoothOn U) (hx : x ∈ U) : (e x).det ≠ 0 := by
  obtain ⟨M, hM⟩ := h.isInvertible x hx
  rw [← hM]
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
theorem IsSmoothOn.volumeDensity_pos (h : e.IsSmoothOn U) (hx : x ∈ U) : 0 < e.volumeDensity x :=
  inv_pos.mpr (abs_pos.mpr (h.det_ne_zero hx))
theorem IsSmoothOn.contDiffOn_volumeDensity (h : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.volumeDensity U := by
  have hd : ContDiffOn ℝ ∞ (fun x => (e x).det) U := by
    simp_rw [det_eq_sum_perm]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    exact contDiffOn_prod fun i _ => (contDiffOn_piLp_iff.mp (h.contDiffOn_basisVector i)) (σ i)
  exact (hd.abs fun y hy => h.det_ne_zero hy).inv fun y hy => (abs_pos.mpr (h.det_ne_zero hy)).ne'
theorem IsSmoothOn.vectorFieldBracket_basisVector (h : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x = ∑ k, e.structureCoeff i j k x • e.basisVector k x := by
  conv_lhs => rw [← h.frame_apply_coframe hx (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x), apply_eq_sum_basisVector]
  rfl
theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [structureCoeff]; rw [VectorField.lieBracket_swap, map_neg]; rfl
theorem connectionCoeff_swap_right (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.connectionCoeff i k j x = -e.connectionCoeff i j k x := by
  simp only [connectionCoeff]; rw [structureCoeff_swap e j k i]; ring
theorem connectionCoeff_sub_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) :
    e.connectionCoeff i j k x - e.connectionCoeff j i k x = e.structureCoeff i j k x := by
  simp only [connectionCoeff]; rw [structureCoeff_swap e i j k]; ring
@[simp] theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : flat.structureCoeff i j k x = 0 := by
  have hv : ∀ a, flat.basisVector a = fun _ => EuclideanSpace.single a 1 := fun _ => rfl
  simp [structureCoeff, VectorField.lieBracket, hv]
@[simp] theorem connectionCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : flat.connectionCoeff i j k x = 0 := by
  simp [connectionCoeff]
@[simp] theorem volumeDensity_flat (x : RealFourSpace) : flat.volumeDensity x = 1 := by
  simp [volumeDensity, flat, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
theorem structureCoeff_eventuallyEq {e' : Frame} (h : e =ᶠ[𝓝 x] e') (i j k : Fin 4) :
    e.structureCoeff i j k =ᶠ[𝓝 x] e'.structureCoeff i j k := by
  have hv : ∀ a, e.basisVector a =ᶠ[𝓝 x] e'.basisVector a := fun a => h.mono fun y hy => by simp [basisVector, hy]
  filter_upwards [h, Filter.EventuallyEq.lieBracket_vectorField (𝕜 := ℝ) (hv i) (hv j)] with y hy hl
  simp only [structureCoeff, coframe, hy, hl]
theorem connectionCoeff_eventuallyEq {e' : Frame} (h : e =ᶠ[𝓝 x] e') (i j k : Fin 4) :
    e.connectionCoeff i j k =ᶠ[𝓝 x] e'.connectionCoeff i j k := by
  filter_upwards [structureCoeff_eventuallyEq h i j k, structureCoeff_eventuallyEq h i k j, structureCoeff_eventuallyEq h j k i] with y h1 h2 h3
  simp only [connectionCoeff, h1, h2, h3]

theorem IsSmoothOn.directionalDeriv_commutator (h : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (i j : Fin 4) : e.directionalDeriv i (e.directionalDeriv j f) x - e.directionalDeriv j (e.directionalDeriv i f) x = ∑ k, e.structureCoeff i j k x • e.directionalDeriv k f x := by
  have := VectorField.fderiv_apply_lieBracket (h.contDiffAt hf hx) minSmoothness_two_le_infty
    (h.differentiableAt (h.contDiffOn_basisVector j) hx) (h.differentiableAt (h.contDiffOn_basisVector i) hx)
  show fderiv ℝ (fun y => fderiv ℝ f y (e.basisVector j y)) x (e.basisVector i x) -
    fderiv ℝ (fun y => fderiv ℝ f y (e.basisVector i y)) x (e.basisVector j x) = _
  rw [← this, h.vectorFieldBracket_basisVector hx, map_sum]
  simp only [map_smul]; rfl
theorem IsSmoothOn.fderiv_eq_sum_directionalDeriv (h : e.IsSmoothOn U) (hx : x ∈ U) (f : RealFourSpace → A) (v : RealFourSpace) :
    fderiv ℝ f x v = ∑ i, e.coframe x v i • e.directionalDeriv i f x := by
  conv_lhs => rw [← h.frame_apply_coframe hx v, apply_eq_sum_basisVector]
  rw [map_sum]; simp only [map_smul]; rfl
end Frame
namespace FrameVectorFieldBracket
open _root_.MonopoleEquations.Frame
theorem vectorFieldBracket_sum_smul (V : RealFourSpace → RealFourSpace) (s : Finset (Fin 4)) (φ : Fin 4 → RealFourSpace → ℝ) (W : Fin 4 → RealFourSpace → RealFourSpace)
    {x : RealFourSpace} (hφ : ∀ l, DifferentiableAt ℝ (φ l) x) (hW : ∀ l, DifferentiableAt ℝ (W l) x) :
    VectorField.lieBracket ℝ V (fun y => ∑ l ∈ s, φ l y • W l y) x =
      ∑ l ∈ s, (fderiv ℝ (φ l) x (V x) • W l x + φ l x • VectorField.lieBracket ℝ V (W l) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [VectorField.lieBracket_eq]
  | insert a s ha ih =>
    have h1 : DifferentiableAt ℝ (fun y => φ a y • W a y) x := (hφ a).smul (hW a)
    have h2 : DifferentiableAt ℝ (fun y => ∑ l ∈ s, φ l y • W l y) x :=
      DifferentiableAt.fun_sum fun l _ => (hφ l).smul (hW l)
    simp only [Finset.sum_insert ha]
    rw [show (fun y => φ a y • W a y + ∑ l ∈ s, φ l y • W l y) =
        (fun y => φ a y • W a y) + (fun y => ∑ l ∈ s, φ l y • W l y) from rfl,
      VectorField.lieBracket_add_right h1 h2,
      VectorField.lieBracket_smul_right (hφ a) (hW a), ih]
def bracketCyclicSummand (e : Frame) (x : RealFourSpace) (a b c m : Fin 4) : ℝ :=
  e.directionalDeriv a (e.structureCoeff b c m) x + ∑ l, e.structureCoeff b c l x * e.structureCoeff a l m x
theorem bracketCyclicSummand_swap (e : Frame) (x : RealFourSpace) (a b c m : Fin 4) : bracketCyclicSummand e x a b c m = -bracketCyclicSummand e x a c b m := by
  have hd : e.directionalDeriv a (e.structureCoeff b c m) x = -e.directionalDeriv a (e.structureCoeff c b m) x := by
    rw [show e.structureCoeff b c m = fun y => -e.structureCoeff c b m y from funext fun y => structureCoeff_swap e c b m y]
    simp only [Frame.directionalDeriv, fderiv_fun_neg, ContinuousLinearMap.neg_apply]
  simp only [bracketCyclicSummand, hd, structureCoeff_swap e c b, neg_mul, Finset.sum_neg_distrib]; ring
theorem vectorFieldBracket_bracket_basisVector {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} (h : e.IsSmoothOn U) (hx : x ∈ U) (a b c : Fin 4) :
    VectorField.lieBracket ℝ (e.basisVector a) (VectorField.lieBracket ℝ (e.basisVector b) (e.basisVector c)) x =
      ∑ m, bracketCyclicSummand e x a b c m • e.basisVector m x := by
  have hU : U ∈ 𝓝 x := h.isOpen.mem_nhds hx
  have heq : VectorField.lieBracket ℝ (e.basisVector b) (e.basisVector c) =ᶠ[𝓝 x]
      fun y => ∑ l, e.structureCoeff b c l y • e.basisVector l y :=
    Filter.eventually_of_mem hU fun y hy => h.vectorFieldBracket_basisVector hy b c
  rw [Filter.EventuallyEq.lieBracket_vectorField_eq Filter.EventuallyEq.rfl heq,
    vectorFieldBracket_sum_smul _ _ _ _ (fun l => h.differentiableAt (h.contDiffOn_structureCoeff b c l) hx) (fun l => h.differentiableAt (h.contDiffOn_basisVector l) hx)]
  simp only [h.vectorFieldBracket_basisVector hx]
  simp only [bracketCyclicSummand, add_smul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_comm
theorem coframe_sum_smul_basisVector {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} (h : e.IsSmoothOn U) (hx : x ∈ U)
    (a : Fin 4 → ℝ) (m : Fin 4) : e.coframe x (∑ m', a m' • e.basisVector m' x) m = a m := by
  rw [map_sum]
  simp only [map_smul, basisVector, h.coframe_apply_frame hx]
  simp [Pi.single_apply]
end FrameVectorFieldBracket
namespace Frame
variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}
theorem IsSmoothOn.cyclic_sum_structureCoeff_eq_zero (h : e.IsSmoothOn U) (hx : x ∈ U) (i j k m : Fin 4) :
    (e.directionalDeriv i (e.structureCoeff j k m) x + ∑ l, e.structureCoeff j k l x * e.structureCoeff i l m x) +
    (e.directionalDeriv j (e.structureCoeff k i m) x + ∑ l, e.structureCoeff k i l x * e.structureCoeff j l m x) +
    (e.directionalDeriv k (e.structureCoeff i j m) x + ∑ l, e.structureCoeff i j l x * e.structureCoeff k l m x) = 0 := by
  have hn := fun a => h.contDiffAt (h.contDiffOn_basisVector a) hx
  have L := VectorField.leibniz_identity_lieBracket minSmoothness_two_le_infty (hn i) (hn j) (hn k)
  rw [VectorField.lieBracket_swap (V := VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j)),
    vectorFieldBracket_bracket_basisVector h hx, vectorFieldBracket_bracket_basisVector h hx, vectorFieldBracket_bracket_basisVector h hx] at L
  simp only [bracketCyclicSummand_swap e x j i k] at L
  have key : ∑ m', (bracketCyclicSummand e x i j k m' + bracketCyclicSummand e x j k i m' + bracketCyclicSummand e x k i j m') • e.basisVector m' x = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib] at L ⊢
    rw [L]; abel
  have := coframe_sum_smul_basisVector h hx (fun m' => bracketCyclicSummand e x i j k m' + bracketCyclicSummand e x j k i m' + bracketCyclicSummand e x k i j m') m
  rw [key, map_zero] at this
  exact this.symm
end Frame
end MonopoleEquations
