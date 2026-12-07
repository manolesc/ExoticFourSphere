import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace LocalJetEnergyBound

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) (hK : K ≤ K') : FrameBoundedOn e S' k' K' := fun x hx =>
  ⟨(h x (hS hx)).1.trans hK, fun j hj => ((h x (hS hx)).2 j (hj.trans hk)).trans hK⟩

theorem smoothBoundedNonlinearity_mono {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {N : RealFourSpace × V → W} {U U' : Set RealFourSpace} {d d' : ℕ} {K : ℝ} (h : SmoothBoundedNonlinearity N U d K)
    (hU : U' ⊆ U) (hd : d' ≤ d) : SmoothBoundedNonlinearity N U' d' K :=
  ⟨h.contDiffOn.mono (prod_mono hU subset_rfl), fun j hj x hx v hv => h.norm_iteratedFDeriv_le j (hj.trans hd) x (hU hx) v hv⟩

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU : U' ⊆ U) (ho : IsOpen U') :
    e.IsSmoothOn U' :=
  ⟨ho, h.contDiffOn.mono hU, fun x hx => h.isInvertible x (hU hx)⟩

theorem isPerturbedSolution_restrict {D : LocalConfiguration 2 2 RepresentationSpace} {NF : Fin 3 → RealFourSpace × RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} {ND : RealFourSpace × RepresentationSpace → RepresentationSpace} {d d' : ℕ}
    {K : ℝ} (h : D.IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings NF ND d K) {S : Set RealFourSpace} (hS : S ⊆ D.domain) (ho : IsOpen S)
    (hd : d' ≤ d) : (D.restrict S).IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings NF ND d' K where
  isSmooth := ⟨isSmoothOn_mono h.isSmooth.frame_isSmoothOn hS ho, h.isSmooth.potential_contDiffOn.mono hS, h.isSmooth.spinor_contDiffOn.mono hS⟩
  frameBoundedOn := frameBoundedOn_mono h.frameBoundedOn hS hd le_rfl
  curvatureNonlinearity_bounded := fun a => smoothBoundedNonlinearity_mono (h.curvatureNonlinearity_bounded a) hS hd
  spinorNonlinearity_bounded := smoothBoundedNonlinearity_mono h.spinorNonlinearity_bounded hS hd
  curvatureNonlinearity_equivariant := fun a x hx => h.curvatureNonlinearity_equivariant a x (hS hx)
  spinorNonlinearity_equivariant := fun x hx => h.spinorNonlinearity_equivariant x (hS hx)
  norm_spinor_le := fun x hx => h.norm_spinor_le x (hS hx)
  curvatureResidual_eq := fun a x hx => h.curvatureResidual_eq a x (hS hx)
  chiralOperator_eq := fun x hx => h.chiralOperator_eq x (hS hx)

theorem one_div_le_volumeDensity {e : Frame} {S : Set RealFourSpace} {K : ℝ} (_hK : 0 < K) (he : e.IsSmoothOn S)
    (hb : FrameBoundedOn e S 0 K) {x : RealFourSpace} (hx : x ∈ S) : 1 / (24 * K ^ 4) ≤ e.volumeDensity x := by
  have hex : ‖e x‖ ≤ K := by
    have := (hb x hx).2 0 le_rfl
    simpa [norm_iteratedFDeriv_zero] using this
  have hent : ∀ i j : Fin 4, |e.basisVector i x j| ≤ K := by
    intro i j
    calc |e.basisVector i x j| = ‖e.basisVector i x j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖e.basisVector i x‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖e x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (e x).le_opNorm _
      _ ≤ K := by simpa using hex
  have hdet : |(e x).det| ≤ 24 * K ^ 4 := by
    rw [FrameVectorFieldBracket.det_eq_sum_perm]
    calc |∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, e.basisVector i x (σ i)|
        ≤ ∑ σ : Equiv.Perm (Fin 4), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, e.basisVector i x (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), K ^ 4 := by
          apply Finset.sum_le_sum; intro σ _
          rw [abs_mul, Finset.abs_prod]
          have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hs, one_mul]
          calc ∏ i, |e.basisVector i x (σ i)| ≤ ∏ _i : Fin 4, K :=
                Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hent i (σ i))
            _ = K ^ 4 := by simp
      _ = 24 * K ^ 4 := by simp [Finset.sum_const, Fintype.card_perm]; norm_num
  have hne : (e x).det ≠ 0 := he.det_ne_zero hx
  have hpos : 0 < |(e x).det| := abs_pos.mpr hne
  rw [Frame.volumeDensity, ← one_div]
  exact one_div_le_one_div_of_le hpos hdet

theorem mul_volume_ball_le_setIntegral {g : RealFourSpace → ℝ} {s b : ℝ} (hint : IntegrableOn g (ball 0 s))
    (hg : ∀ x ∈ ball (0 : RealFourSpace) s, b ≤ g x) :
    b * volume.real (ball (0 : RealFourSpace) s) ≤ ∫ x in ball (0 : RealFourSpace) s, g x := by
  have hc : IntegrableOn (fun _ => b) (ball (0 : RealFourSpace) s) := integrableOn_const measure_ball_lt_top.ne
  calc b * volume.real (ball (0 : RealFourSpace) s) = ∫ _ in ball (0 : RealFourSpace) s, b := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := setIntegral_mono_on hc hint measurableSet_ball hg

theorem abs_structureCoeff_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {K : ℝ}
    (hb : FrameBoundedOn e U 1 K) (i j k : Fin 4) : |e.structureCoeff i j k x| ≤ 2 * K ^ 3 := by
  have hK := hb x hx
  have h0 : ‖e x‖ ≤ K := by simpa [norm_iteratedFDeriv_zero] using hK.2 0 (by norm_num)
  have h1 : ‖fderiv ℝ e x‖ ≤ K := by simpa [norm_iteratedFDeriv_one] using hK.2 1 le_rfl
  have hco : ‖e.coframe x‖ ≤ K := hK.1
  have hK0 : 0 ≤ K := (norm_nonneg _).trans h0
  have hd : DifferentiableAt ℝ e x :=
    (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hv : ∀ m, ‖e.basisVector m x‖ ≤ K := fun m => by
    unfold Frame.basisVector
    calc _ ≤ ‖e x‖ * ‖(EuclideanSpace.single m (1:ℝ) : RealFourSpace)‖ := (e x).le_opNorm _
      _ ≤ K := by simpa using h0
  have hdv : ∀ m w, fderiv ℝ (e.basisVector m) x w = fderiv ℝ e x w (EuclideanSpace.single m 1) := by
    intro m w
    have : HasFDerivAt (e.basisVector m)
        ((ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single m (1:ℝ))).comp (fderiv ℝ e x)) x :=
      (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single m (1:ℝ))).hasFDerivAt.comp x hd.hasFDerivAt
    rw [this.fderiv]; rfl
  have hdvb : ∀ m w, ‖fderiv ℝ (e.basisVector m) x w‖ ≤ K * ‖w‖ := by
    intro m w; rw [hdv]
    calc _ ≤ ‖fderiv ℝ e x w‖ * ‖(EuclideanSpace.single m (1:ℝ) : RealFourSpace)‖ := (fderiv ℝ e x w).le_opNorm _
      _ = ‖fderiv ℝ e x w‖ := by simp
      _ ≤ ‖fderiv ℝ e x‖ * ‖w‖ := (fderiv ℝ e x).le_opNorm w
      _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have hlb : ‖VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x‖ ≤ 2 * K ^ 2 := by
    simp only [VectorField.lieBracket]
    calc _ ≤ ‖fderiv ℝ (e.basisVector j) x (e.basisVector i x)‖ + ‖fderiv ℝ (e.basisVector i) x (e.basisVector j x)‖ := norm_sub_le _ _
      _ ≤ K * K + K * K := add_le_add ((hdvb j _).trans (mul_le_mul_of_nonneg_left (hv i) hK0))
          ((hdvb i _).trans (mul_le_mul_of_nonneg_left (hv j) hK0))
      _ = 2 * K ^ 2 := by ring
  unfold Frame.structureCoeff
  calc |e.coframe x (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) k|
      ≤ ‖e.coframe x (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x)‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
    _ ≤ ‖e.coframe x‖ * ‖VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x‖ := (e.coframe x).le_opNorm _
    _ ≤ K * (2 * K ^ 2) := mul_le_mul hco hlb (norm_nonneg _) hK0
    _ = 2 * K ^ 3 := by ring

theorem abs_connectionCoeff_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {K : ℝ}
    (hb : FrameBoundedOn e U 1 K) (i j k : Fin 4) : |e.connectionCoeff i j k x| ≤ 3 * K ^ 3 := by
  unfold Frame.connectionCoeff
  have h1 := abs_structureCoeff_le he hx hb i j k
  have h2 := abs_structureCoeff_le he hx hb i k j
  have h3 := abs_structureCoeff_le he hx hb j k i
  rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have a1 := abs_sub (e.structureCoeff i j k x - e.structureCoeff i k j x) (e.structureCoeff j k i x)
  have a2 := abs_sub (e.structureCoeff i j k x) (e.structureCoeff i k j x)
  linarith

def quaternionBasisProductNormSum : ℝ := ∑ j : Fin 4, ∑ k : Fin 4, ‖quaternionBasis k * star (quaternionBasis j)‖

theorem norm_selfDualConnectionForm_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {K : ℝ}
    (hb : FrameBoundedOn e U 1 K) (i : Fin 4) : ‖e.selfDualConnectionForm x i‖ ≤ 3 * K ^ 3 / 4 * quaternionBasisProductNormSum := by
  unfold Frame.selfDualConnectionForm quaternionBasisProductNormSum
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hl : |e.connectionCoeff i j k x / 4| ≤ 3 * K ^ 3 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (abs_connectionCoeff_le he hx hb i j k) (by norm_num)
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

end LocalJetEnergyBound
end MonopoleEquations
