import MonopoleEquations.ThinTubeGluing.RotatedNonlinearitySymmetry
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RotatedNonlinearity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem natCast_le_top (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by norm_cast; exact le_top

def uPlaneRightHandSide (N : ℂ → MatterSpace → EquationSpace) (p : ℂ × MatterSpace) : EquationSpace :=
  equationSymmetryAction (spinFrameChange p.1) (N (threeHalvesPow p.1) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange p.1)) p.2))

theorem rhsFromZetaFrame_eq_uPlaneRightHandSide (N : ℂ → MatterSpace → EquationSpace) (x : RealFourSpace) (v : MatterSpace) : rhsFromZetaFrame N x v = uPlaneRightHandSide N (planeComplexCoord x, v) := rfl

theorem norm_positiveAction_rotationLift (α : ℝ) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction (rotationLift α 1) v‖ = ‖v‖ := by
  rw [positiveAction_rotationLift_one_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_quaternionExpJ, one_mul]

def complexCoordCLM : RealFourSpace →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := planeComplexCoord
    map_add' := fun x y => Complex.ext (by simp [planeComplexCoord]) (by simp [planeComplexCoord])
    map_smul' := fun c x => Complex.ext (by simp [planeComplexCoord]) (by simp [planeComplexCoord]) }

theorem complexCoordCLM_apply (x : RealFourSpace) : complexCoordCLM x = planeComplexCoord x := rfl

def complexCoordProdMap : RealFourSpace × MatterSpace →L[ℝ] ℂ × MatterSpace := complexCoordCLM.prodMap (ContinuousLinearMap.id ℝ MatterSpace)

theorem rhsFromZetaFrame_uncurry_eq_comp (N : ℂ → MatterSpace → EquationSpace) : (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame N p.1 p.2) = uPlaneRightHandSide N ∘ complexCoordProdMap := rfl

theorem quaternionExpJ_eq_cos_add_sin (t : ℝ) : quaternionExpJ t = Real.cos t • (1 : ℍ) + Real.sin t • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ]

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun t => Real.cos t • (1 : ℍ) + Real.sin t • quaternionMk 0 0 1 0 := funext quaternionExpJ_eq_cos_add_sin
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem contDiff_rotationLift : ContDiff ℝ ∞ (fun α : ℝ => rotationLift α (1 : GaugeAmbientAlgebra 2 2)) := by
  show ContDiff ℝ ∞ (fun α : ℝ => (quaternionExpJ (-α / 2), quaternionExpJ (α / 2), (1 : GaugeAmbientAlgebra 2 2)))
  exact (contDiff_quaternionExpJ.comp (contDiff_id.neg.div_const 2)).prodMk
    ((contDiff_quaternionExpJ.comp (contDiff_id.div_const 2)).prodMk contDiff_const)

theorem contDiff_positiveAction : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.positiveAction k) := by
  show ContDiff ℝ ∞ (fun k : SpinGaugeMonoid 2 2 => (bifundamentalDoubletFirstRep.quaternionMul k.1).comp (bifundamentalDoubletFirstRep.groupAction k.2.2))
  exact (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp contDiff_fst).clm_comp (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))

section
variable [hA : Fact FrameChangeActionProperties]

theorem uPlaneRightHandSide_eq_rotatedNonlinearity (N : ℂ → MatterSpace → EquationSpace) (u : ℂ) (v : MatterSpace) : uPlaneRightHandSide N (u, v) = rotatedNonlinearity N (Complex.arg u / 2) (threeHalvesPow u) v := by
  simp only [uPlaneRightHandSide, DeckPeriodicTubeSolutions.spinFrameChange, rotatedNonlinearity, star_rotationLift_one]

theorem rotatedNonlinearity_eq_zero_of_norm {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (α : ℝ) (z : ℂ) (v : MatterSpace)
    (h : ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ ∨ 10 ≤ ‖v‖) : rotatedNonlinearity N α z v = 0 := by
  unfold rotatedNonlinearity
  rw [hN.eq_zero_of_outside_annulus z _ (by rwa [norm_positiveAction_rotationLift]), map_zero]

theorem contDiffOn_rotatedNonlinearity {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) {U : Set ℂ} {a : ℂ → ℝ} {ψ : ℂ → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => rotatedNonlinearity N (a p.1) (ψ p.1) p.2) (U ×ˢ univ) := by
  have hm : MapsTo Prod.fst (U ×ˢ (univ : Set MatterSpace)) U := fun p hp => hp.1
  have ha' : ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => a p.1) (U ×ˢ univ) := ha.comp contDiff_fst.contDiffOn hm
  have hψ' : ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => ψ p.1) (U ×ˢ univ) := hψ.comp contDiff_fst.contDiffOn hm
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => bifundamentalDoubletFirstRep.positiveAction (rotationLift (-a p.1) 1)) (U ×ˢ univ) :=
    contDiff_positiveAction.comp_contDiffOn (contDiff_rotationLift.comp_contDiffOn ha'.neg)
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => bifundamentalDoubletFirstRep.positiveAction (rotationLift (-a p.1) 1) p.2) (U ×ˢ univ) :=
    h1.clm_apply contDiffOn_snd
  have h3 : ContDiffOn ℝ ∞ (fun p : ℂ × MatterSpace => N (ψ p.1) (bifundamentalDoubletFirstRep.positiveAction (rotationLift (-a p.1) 1) p.2)) (U ×ˢ univ) :=
    hN.contDiff.comp_contDiffOn (hψ'.prodMk h2)
  exact (contDiff_equationSymmetryAction.comp_contDiffOn (contDiff_rotationLift.comp_contDiffOn ha')).clm_apply h3

variable [hM : Fact BranchedCoverMetricProperties]

theorem norm_threeHalvesPow (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := (hM.out.2.1 u).1

theorem contDiff_uPlaneRightHandSide {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hR : 0 < R₁) (hN : AnnularEquivariantPerturbation R₁ R₂ N) :
    ContDiff ℝ ∞ (uPlaneRightHandSide N) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, v₀⟩
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    have hO : IsOpen {p : ℂ × MatterSpace | ‖p.1‖ ^ (3 / 2 : ℝ) < R₁} :=
      isOpen_lt ((continuous_fst.norm).rpow_const fun _ => Or.inr (by norm_num)) continuous_const
    have hmem : ((0 : ℂ), v₀) ∈ {p : ℂ × MatterSpace | ‖p.1‖ ^ (3 / 2 : ℝ) < R₁} := by
      show ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ) < R₁
      rw [norm_zero, Real.zero_rpow (by norm_num)]; exact hR
    refine (contDiffAt_const (c := (0 : EquationSpace))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hmem] with p hp
    rw [show p = (p.1, p.2) from rfl, uPlaneRightHandSide_eq_rotatedNonlinearity]
    exact rotatedNonlinearity_eq_zero_of_norm hN _ _ _ (Or.inl (by rw [norm_threeHalvesPow]; exact hp.le))
  · set β := Complex.arg u₀
    have hC := hM.out.2.2.2 β
    set U := {u : ℂ | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}
    have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
    have hu : u₀ ∈ U := by
      show u₀ * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane
      have h2 := Complex.norm_mul_exp_arg_mul_I u₀
      have : u₀ * Complex.exp (-β * Complex.I) = (‖u₀‖ : ℂ) := by
        conv_lhs => rw [← h2]
        rw [mul_assoc, ← Complex.exp_add]; simp [β]
      rw [this]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hu₀)
    have hψ : ContDiffOn ℝ ∞ (fun u => Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I))) U :=
      (hC.differentiableOn.contDiffOn hU).restrict_scalars ℝ
    have hG := contDiffOn_rotatedNonlinearity hN hC.contDiffOn_arg hψ
    refine (hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hu, mem_univ _⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hu, mem_univ v₀⟩] with p hp
    obtain ⟨-, n, hα, hz⟩ := exists_threeHalvesPow_rotate_eq_neg_one_zpow_mul β hp.1
    rw [show p = (p.1, p.2) from rfl, uPlaneRightHandSide_eq_rotatedNonlinearity]
    simp only
    rw [hα, hz, rotatedNonlinearity_add_int_mul_pi hN]

theorem uPlaneRightHandSide_eq_zero_of_norm {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (u : ℂ) (v : MatterSpace)
    (h : ‖threeHalvesPow u‖ ≤ R₁ ∨ R₂ ≤ ‖threeHalvesPow u‖ ∨ 10 ≤ ‖v‖) : uPlaneRightHandSide N (u, v) = 0 := by
  rw [uPlaneRightHandSide_eq_rotatedNonlinearity]; exact rotatedNonlinearity_eq_zero_of_norm hN _ _ _ h

theorem hasCompactSupport_uPlaneRightHandSide {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) : HasCompactSupport (uPlaneRightHandSide N) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ × MatterSpace) (max (max 1 R₂) 10)) fun p hp => ?_
  rw [mem_closedBall, dist_zero_right, not_le, Prod.norm_def, lt_max_iff] at hp
  rw [show p = (p.1, p.2) from rfl]
  apply uPlaneRightHandSide_eq_zero_of_norm hN
  rcases hp with h | h
  · right; left
    have h1 : 1 ≤ ‖p.1‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h.le
    rw [norm_threeHalvesPow]
    calc R₂ ≤ ‖p.1‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h.le
      _ ≤ ‖p.1‖ ^ (3 / 2 : ℝ) := Real.self_le_rpow_of_one_le h1 (by norm_num)
  · right; right; exact le_trans (le_max_right _ _) h.le
end

theorem hasCompactSupport_uncurry_of_admissiblePerturbation {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) :
    HasCompactSupport (fun p : ℂ × MatterSpace => N p.1 p.2) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ × MatterSpace) (max R₂ 10)) fun p hp => ?_
  rw [mem_closedBall, dist_zero_right, not_le, Prod.norm_def, lt_max_iff] at hp
  apply hN.eq_zero_of_outside_annulus
  rcases hp with h | h
  · right; left; exact le_trans (le_max_left _ _) h.le
  · right; right; exact le_trans (le_max_right _ _) h.le

theorem exists_bound_iteratedFDeriv_of_hasCompactSupport {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f p‖ ≤ C := by
  have : ∀ j : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ C := fun j =>
    (hf.continuous_iteratedFDeriv (natCast_le_top j)).bounded_above_of_compact_support (hc.iteratedFDeriv j)
  choose C hC using this
  refine ⟨∑ j ∈ Finset.range (k + 1), |C j|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun p j hj => ?_⟩
  exact (hC j p).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

theorem norm_iteratedFDeriv_comp_complexCoordProdMap_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × MatterSpace → F} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (p : RealFourSpace × MatterSpace) :
    ‖iteratedFDeriv ℝ j (f ∘ complexCoordProdMap) p‖ ≤ ‖iteratedFDeriv ℝ j f (complexCoordProdMap p)‖ * ‖complexCoordProdMap‖ ^ j := by
  rw [complexCoordProdMap.iteratedFDeriv_comp_right hf p (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

end RotatedNonlinearity
end MonopoleEquations
