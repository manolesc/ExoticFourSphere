import MonopoleEquations.ThinTubeGluing.ContDiffUniformEstimates
import MonopoleEquations.ThinTubeGluing.FrameJetLinearizedDeformation
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem exists_iteratedFDerivNormLe_of_isCompact {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : RealFourSpace → W} (hF : ContDiff ℝ ∞ F)
    {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, IteratedFDerivNormLe F x k C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x =>
    ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i F x‖)
    (continuous_finset_sum _ (fun i _ => (hF.continuous_iteratedFDeriv (natCast_le_infty i)).norm)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx i hi => ?_⟩
  have h1 := hC x hx
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖iteratedFDeriv ℝ i F x‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i F x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i F x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))

theorem contDiff_fderiv {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2

theorem mem_tube_of_mem_box {J ρ : ℝ} {x : RealFourSpace} (hJ : J < ρ) (hx : x ∈ box 4 J) : x ∈ tube ρ :=
  show threeHalvesRadius x < ρ from lt_of_le_of_lt hx.2.2 hJ

abbrev FrameJetFieldProd : Type := (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) × FieldSpace
def inclFrameDeriv : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] FrameJetFieldProd := ContinuousLinearMap.inl ℝ _ _
def inclFrameSecondDeriv : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] FrameJetFieldProd :=
  ContinuousLinearMap.inr ℝ (RealFourSpace →L[ℝ] RealFourSpace) _ ∘L ContinuousLinearMap.inl ℝ _ FieldSpace
def inclField : FieldSpace →L[ℝ] FrameJetFieldProd :=
  ContinuousLinearMap.inr ℝ (RealFourSpace →L[ℝ] RealFourSpace) _ ∘L ContinuousLinearMap.inr ℝ (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace) FieldSpace

theorem iteratedFDerivNormLe_frameJet_sub {ρ θ : ℝ} {e e0 : Frame} {c z : RealFourSpace → FieldSpace} {x : RealFourSpace} {k : ℕ} (hU : IsOpen (tube ρ))
    (hx : x ∈ tube ρ) (he : ContDiffOn ℝ ∞ e (tube ρ)) (he0 : ContDiff ℝ ∞ e0) (hc : ContDiffOn ℝ ∞ c (tube ρ))
    (hz : ContDiff ℝ ∞ z) (h1 : IteratedFDerivNormLe (fun y => e y - e0 y) x (k + 1) θ) (h2 : IteratedFDerivNormLe (fun y => c y - z y) x k θ) :
    IteratedFDerivNormLe (fun y => ((e y, fderiv ℝ e y, c y) : FrameJetFieldProd) - (e0 y, fderiv ℝ e0 y, z y)) x k
      ((‖inclFrameDeriv‖ + ‖inclFrameSecondDeriv‖ + ‖inclField‖) * θ) := by
  have hn := hU.mem_nhds hx
  have hfe := contDiffOn_fderiv_of_isOpen he hU
  have hfe₀ := contDiff_fderiv he0
  have hdd : fderiv ℝ (fun y => e y - e0 y) =ᶠ[𝓝 x] fun y => fderiv ℝ e y - fderiv ℝ e0 y := by
    filter_upwards [hn] with y hy
    exact fderiv_fun_sub (differentiableAt_of_contDiffOn_of_isOpen he hU hy) (he0.differentiable (by simp) y)
  have J1 := iteratedFDerivNormLe_continuousLinearMap_comp inclFrameDeriv ((he.sub he0.contDiffOn).contDiffAt hn) (h1.mono (k' := k) (by omega) le_rfl)
  have J2 := iteratedFDerivNormLe_continuousLinearMap_comp inclFrameSecondDeriv ((hfe.sub hfe₀.contDiffOn).contDiffAt hn) (iteratedFDerivNormLe_congr hdd (iteratedFDerivNormLe_fderiv h1))
  have J3 := iteratedFDerivNormLe_continuousLinearMap_comp inclField ((hc.sub hz.contDiffOn).contDiffAt hn) h2
  have c1 : ContDiffAt ℝ ∞ (fun y => inclFrameDeriv (e y - e0 y)) x :=
    inclFrameDeriv.contDiff.contDiffAt.comp x ((he.sub he0.contDiffOn).contDiffAt hn)
  have c2 : ContDiffAt ℝ ∞ (fun y => inclFrameSecondDeriv (fderiv ℝ e y - fderiv ℝ e0 y)) x :=
    inclFrameSecondDeriv.contDiff.contDiffAt.comp x ((hfe.sub hfe₀.contDiffOn).contDiffAt hn)
  have c3 : ContDiffAt ℝ ∞ (fun y => inclField (c y - z y)) x :=
    inclField.contDiff.contDiffAt.comp x ((hc.sub hz.contDiffOn).contDiffAt hn)
  have J := iteratedFDerivNormLe_add (c1.add c2) c3 (iteratedFDerivNormLe_add c1 c2 J1 J2) J3
  have heq : (fun y => inclFrameDeriv (e y - e0 y) + inclFrameSecondDeriv (fderiv ℝ e y - fderiv ℝ e0 y) + inclField (c y - z y)) =
      fun y => ((e y, fderiv ℝ e y, c y) : FrameJetFieldProd) - (e0 y, fderiv ℝ e0 y, z y) := by
    funext y
    simp [inclFrameDeriv, inclFrameSecondDeriv, inclField]
  rw [heq] at J
  exact J.mono le_rfl (le_of_eq (by ring))

theorem exists_iteratedFDerivNormLe_linearizedDeformationMap_sub [Fact CoverCoordinateDeckProperties] (k : ℕ) (J η : ℝ) (hη : 0 < η) (z : RealFourSpace → FieldSpace) (hz : ContDiff ℝ ∞ z) :
    ∃ θ > 0, ∀ (ρ : ℝ) (e : Frame) (c : RealFourSpace → FieldSpace), J < ρ → e.IsSmoothOn (tube ρ) → ContDiffOn ℝ ∞ c (tube ρ) →
    (∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => e y - branchedCoverMetric.orthonormalFrame y) x (k + 1) θ) → (∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => c y - z y) x k θ) →
    ∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => linearizedDeformationMap (e y, fderiv ℝ e y, c y) - linearizedDeformationMap (branchedCoverMetric.orthonormalFrame y, fderiv ℝ branchedCoverMetric.orthonormalFrame y, z y)) x k η := by
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hTT, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hwfc : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 hwf.contDiffOn
  set f0 : RealFourSpace → FrameJetFieldProd := fun y => (branchedCoverMetric.orthonormalFrame y, fderiv ℝ branchedCoverMetric.orthonormalFrame y, z y) with hf0d
  have hf0 : ContDiff ℝ ∞ f0 := hwfc.prodMk ((contDiff_fderiv hwfc).prodMk hz)
  have hK : IsCompact (box 4 J) := (hbox 4 J).1
  have hK' : IsCompact (f0 '' box 4 J) := hK.image hf0.continuous
  have hK'O : f0 '' box 4 J ⊆ invertibleFrameJetSet := by
    rintro _ ⟨y, -, rfl⟩
    exact hwf.isInvertible y trivial
  obtain ⟨B0, hB00, hB0⟩ := exists_iteratedFDerivNormLe_of_isCompact hf0 hK k
  set cst := ‖inclFrameDeriv‖ + ‖inclFrameSecondDeriv‖ + ‖inclField‖ with hcst
  have hcst0 : 0 ≤ cst := by positivity
  obtain ⟨θb, hθb, hcs⟩ := exists_pos_iteratedFDerivNormLe_comp_sub (E := RealFourSpace) k (FieldSpace →L[ℝ] DeformationTarget) linearizedDeformationMap invertibleFrameJetSet (f0 '' box 4 J) isOpen_invertibleFrameJetSet hK' hK'O
    contDiffOn_linearizedDeformationMap (B0 + cst) η hη
  refine ⟨min 1 (θb / (cst + 1)), by positivity, ?_⟩
  intro ρ e c hJ he hc hfr hcz x hx
  set θ := min 1 (θb / (cst + 1)) with hθ
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ0 : 0 ≤ θ := by positivity
  have hcθ : cst * θ ≤ θb := by
    have : θ ≤ θb / (cst + 1) := min_le_right _ _
    calc cst * θ ≤ cst * (θb / (cst + 1)) := mul_le_mul_of_nonneg_left this hcst0
      _ ≤ θb := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hU := (hTT ρ).1
  have hxU := mem_tube_of_mem_box hJ hx
  have hd := iteratedFDerivNormLe_frameJet_sub hU hxU he.contDiffOn hwfc hc hz (hfr x hx) (hcz x hx)
  set f : RealFourSpace → FrameJetFieldProd := fun y => (e y, fderiv ℝ e y, c y) with hfd
  have hf : ContDiffOn ℝ ∞ f (tube ρ) := he.contDiffOn.prodMk ((contDiffOn_fderiv_of_isOpen he.contDiffOn hU).prodMk hc)
  have hJf0 : IteratedFDerivNormLe f0 x k (B0 + cst) := (hB0 x hx).mono le_rfl (by linarith)
  have hJf : IteratedFDerivNormLe f x k (B0 + cst) := by
    have h := iteratedFDerivNormLe_add (hf0.contDiffAt) ((hf.sub hf0.contDiffOn).contDiffAt (hU.mem_nhds hxU)) (hB0 x hx) hd
    refine iteratedFDerivNormLe_congr (Filter.Eventually.of_forall fun y => ?_) (h.mono le_rfl ?_)
    · simp
    · nlinarith
  exact hcs f f0 (tube ρ) x hU hxU hf hf0.contDiffOn (fun y hy => he.isInvertible y hy) (fun y _ => hwf.isInvertible y trivial)
    ⟨x, hx, rfl⟩ hJf hJf0 (hd.mono le_rfl hcθ)

end FrameJetLinearization
end MonopoleEquations
