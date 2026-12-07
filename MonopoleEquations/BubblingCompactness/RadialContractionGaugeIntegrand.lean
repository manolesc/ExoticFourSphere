import MonopoleEquations.BubblingCompactness.RadialContractionGaugeEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set Real
noncomputable section
namespace MonopoleEquations
namespace RadialContractionGauge

variable {r s : ℕ}

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) := isOpen_ball.sdiff isClosed_closedBall

theorem ne_of_mem_annulus {p x : RealFourSpace} {a b : ℝ} (ha : 0 ≤ a) (hx : x ∈ annulus p a b) : x ≠ p := by
  intro h
  have := (mem_annulus.1 hx).1
  rw [h, sub_self, norm_zero] at this
  linarith

def contractionGaugeIntegrand (m : ℝ) (p : RealFourSpace) (A : GaugePotential r s) (g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) (i : Fin 4) (t : ℝ) :
    InfinitesimalGaugeAlgebra r s :=
  InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) (∑ m', ∑ n, (fderiv ℝ (radialContraction m p) (t, x) (1, 0) m' *
    fderiv ℝ (radialContraction m p) (t, x) (0, EuclideanSpace.single i 1) n) •
      fieldStrength Frame.flat A (radialContraction m p (t, x)) m' n)

theorem continuousOn_contractionGaugeIntegrand {m a b : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m < b) {p : RealFourSpace} {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A (annulus p a b)) {g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace} (hx : x ∈ annulus p a b)
    (hg : ContinuousOn (fun t => g (t, x)) (Icc 0 1)) (i : Fin 4) :
    ContinuousOn (contractionGaugeIntegrand m p A g x i) (Icc 0 1) := by
  have hH := contDiffOn_radialContraction m p ha (b := b)
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ annulus p a b) := isOpen_univ.prod (isOpen_annulus p a b)
  have hlin : Continuous fun t : ℝ => ((t, x) : ℝ × RealFourSpace) := continuous_id.prodMk continuous_const
  have hmem : ∀ t : ℝ, ((t, x) : ℝ × RealFourSpace) ∈ (univ : Set ℝ) ×ˢ annulus p a b := fun t => ⟨mem_univ _, hx⟩
  have hD : Continuous fun t : ℝ => fderiv ℝ (radialContraction m p) (t, x) :=
    (hH.continuousOn_fderiv_of_isOpen hopen (by simp)).comp_continuous hlin hmem
  have hHc : Continuous fun t : ℝ => radialContraction m p (t, x) := hH.continuousOn.comp_continuous hlin hmem
  have hF : ∀ m' n, Continuous fun t : ℝ => fieldStrength Frame.flat A (radialContraction m p (t, x)) m' n := fun m' n =>
    (contDiffOn_fieldStrength_flat (isOpen_annulus p a b) hA m' n).continuousOn.comp_continuous hHc
      (fun t => radialContraction_mem_annulus ha ham hmb p t hx)
  have hc : ∀ v : ℝ × RealFourSpace, ∀ n, Continuous fun t : ℝ => fderiv ℝ (radialContraction m p) (t, x) v n := fun v n =>
    (PiLp.continuous_apply 2 _ n).comp (hD.clm_apply continuous_const)
  apply continuousOn_adjointAction hg
  apply Continuous.continuousOn
  exact continuous_finsetSum _ fun m' _ => continuous_finsetSum _ fun n _ =>
    ((hc _ m').mul (hc _ n)).smul (hF m' n)

theorem sum_smul_adjointAction (u : GaugeAmbientAlgebra r s) (v : RealFourSpace) (Z : Fin 4 → InfinitesimalGaugeAlgebra r s) :
    ∑ k, v k • InfinitesimalGaugeAlgebra.adjointAction u (Z k) = InfinitesimalGaugeAlgebra.adjointAction u (∑ k, v k • Z k) := by
  simp [map_sum, map_smul]

theorem sum_smul_contractionGaugeIntegrand_eq_zero {m : ℝ} {p : RealFourSpace} (A : GaugePotential r s) (g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s) {x : RealFourSpace} (hxp : x ≠ p)
    (t : ℝ) : ∑ k, (x - p) k • contractionGaugeIntegrand m p A g x k t = 0 := by
  simp only [contractionGaugeIntegrand]
  rw [sum_smul_adjointAction, sum_smul_sum_sum_apply_single (fderiv ℝ (radialContraction m p) (t, x)) (x - p) (fderiv ℝ (radialContraction m p) (t, x) (1, 0)),
    fderiv_radialContraction_radial m p t hxp, fderiv_radialContraction_time m p t hxp]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [sum_sum_smul_antisymm_eq_zero _ (fun m n => fieldStrength_flat_antisymm A _ m n)]
  simp

theorem div_rpow_le_add_of_div_eq_div {a b m rr d : ℝ} (ha : 0 < a) (hm0 : 0 < m) (hb : 0 < b) (hrr : 0 < rr) (hd : 0 < d)
    (hmb' : m / b = a / m) : (a / m) ^ d ≤ (a / rr) ^ d + (rr / b) ^ d := by
  rcases le_total rr m with h | h
  · have : (a / m) ^ d ≤ (a / rr) ^ d :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left ha.le hrr h) hd.le
    have : 0 ≤ (rr / b) ^ d := by positivity
    linarith
  · have : (a / m) ^ d ≤ (rr / b) ^ d := by
      rw [← hmb']
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h hb.le) hd.le
    have : 0 ≤ (a / rr) ^ d := by positivity
    linarith

end RadialContractionGauge
end MonopoleEquations
