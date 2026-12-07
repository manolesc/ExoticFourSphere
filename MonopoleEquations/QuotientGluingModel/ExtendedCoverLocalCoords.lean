import MonopoleEquations.QuotientGluingModel.RelativeNormalSizeDomain
import Mathlib.Analysis.Real.Pi.Bounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem isOpen_middleDomain (hT : g.TopologicalProperties) : IsOpen g.middleDomain := hT.isOpen_pieceDomain (.middle, true)

theorem eventually_mem_normalizedTubeDomain_middleDomain (hS : g.NormalizedTubeChartProperties) (hT : g.TopologicalProperties) {D : TubeFace} {ψ : ComplexTwoSpace → ComplexTwoSpace} {y : ComplexTwoSpace}
    (hc : ContinuousAt ψ y) (hp : ψ y ∈ g.normalizedTubeDomain D) (hm : g.normalizedTubeChart D (ψ y) ∈ g.middleDomain) :
    ∀ᶠ y' in 𝓝 y, ψ y' ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (ψ y') ∈ g.middleDomain := by
  have h1 : ∀ᶠ y' in 𝓝 y, ψ y' ∈ g.normalizedTubeDomain D := hc.preimage_mem_nhds ((hS.isOpen_normalizedTubeDomain D).mem_nhds hp)
  have hct : ContinuousAt (g.normalizedTubeChart D ∘ ψ) y := (continuousAt_of_isSmoothLocalDiffeomorphAt (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ hp)).comp hc
  have h2 : ∀ᶠ y' in 𝓝 y, g.normalizedTubeChart D (ψ y') ∈ g.middleDomain :=
    hct.preimage_mem_nhds ((isOpen_middleDomain hT).mem_nhds hm)
  exact h1.and h2

def sheetTwistPhase (g : GluingData) (j : ℤ) (z : ℂ) : ℂ := exp (-((π * g.twists.areaTwist (g.areaCoord (z.re - j * g.depth)) : ℝ) : ℂ) * I)

def sheetTubeMap (g : GluingData) (j : ℤ) (y : ComplexTwoSpace) : ComplexTwoSpace := (y.1 * sheetTwistPhase g j y.2, exp (y.2 - j * g.depth))

theorem contDiff_sheetTwistPhase (g : GluingData) (j : ℤ) : ContDiff ℝ ∞ (sheetTwistPhase g j) := by
  have hbe := g.twists.contDiff_areaTwist
  have hS := g.contDiff_areaCoord
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := reCLM.contDiff
  have hof : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => π * g.twists.areaTwist (g.areaCoord (z.re - j * g.depth))) :=
    contDiff_const.mul (hbe.comp (hS.comp (hre.sub contDiff_const)))
  exact Complex.contDiff_exp.comp (((hof.comp h1).neg).mul contDiff_const)

theorem isSmoothLocalDiffeomorphAt_sheetTubeMap (g : GluingData) (j : ℤ) (y : ComplexTwoSpace) : IsSmoothLocalDiffeomorphAt (sheetTubeMap g j) y := by
  have h := isSmoothLocalDiffeomorphAt_comp (isSmoothLocalDiffeomorphAt_exp_sub_snd (j * g.depth) y.2 (x := (y.1 * sheetTwistPhase g j y.2, y.2)) (by simp [Real.pi_pos]))
    (isSmoothLocalDiffeomorphAt_fst_mul isOpen_univ (contDiff_sheetTwistPhase g j).contDiffOn (fun z _ => exp_ne_zero _) (x := y) trivial) rfl
  exact h

theorem logNorm_exp_sub (z : ℂ) (j : ℤ) (L : ℝ) : logNorm (exp (z - j * L)) = z.re - j * L := by
  rw [logNorm_exp]; simp

theorem sheetTwistPhase_mul_exp_areaTwist_eq_one (g : GluingData) (j : ℤ) (z : ℂ) :
    sheetTwistPhase g j z * exp (π * g.twists.areaTwist (g.areaCoord (z.re - j * g.depth)) * I) = 1 := by
  rw [sheetTwistPhase, ← exp_add]
  have : (-((π * g.twists.areaTwist (g.areaCoord (z.re - j * g.depth)) : ℝ) : ℂ) * I +
      π * g.twists.areaTwist (g.areaCoord (z.re - j * g.depth)) * I) = 0 := by push_cast; ring
  rw [this, exp_zero]

theorem exists_local_extendedCoverCoords_horizontalDeck (hS : g.NormalizedTubeChartProperties) (hT : g.TopologicalProperties) (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) (hmA : a.2 ∈ g.middleDomain)
    (ha1 : a.1 = (.middle, true)) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (j : ℤ) (ha2 : g.normalizedTubeChart .horizontalDeck p = a.2)
    (hp2 : p.2 = exp (y.2 - j * g.depth)) (hy1 : y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I)) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasExtendedCoverCoords y' (a.1, φ y') := by
  have hlg : logNorm p.2 = y.2.re - j * g.depth := by rw [hp2, logNorm_exp_sub]
  have hpsi : sheetTubeMap g j y = p := by
    have e := sheetTwistPhase_mul_exp_areaTwist_eq_one g j y.2
    apply Prod.ext
    · show y.1 * sheetTwistPhase g j y.2 = p.1
      rw [hy1, hlg, mul_assoc, mul_comm (cexp _) (sheetTwistPhase g j y.2), e, mul_one]
    · exact hp2.symm
  have hld : IsSmoothLocalDiffeomorphAt (sheetTubeMap g j) y := isSmoothLocalDiffeomorphAt_sheetTubeMap g j y
  refine ⟨g.normalizedTubeChart .horizontalDeck ∘ sheetTubeMap g j, isSmoothLocalDiffeomorphAt_comp (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalDeck p hp) hld hpsi, ?_, ?_⟩
  · simp [hpsi, ha2]
  · have hev := eventually_mem_normalizedTubeDomain_middleDomain hS hT (continuousAt_of_isSmoothLocalDiffeomorphAt hld) (by rw [hpsi]; exact hp) (by rw [hpsi, ha2]; exact hmA)
    refine hev.mono fun y' hy' => ⟨hy'.2, Or.inl ⟨ha1, sheetTubeMap g j y', hy'.1, j, rfl, rfl, ?_⟩⟩
    show y'.1 = y'.1 * sheetTwistPhase g j y'.2 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm (exp (y'.2 - j * g.depth)))) * I)
    rw [logNorm_exp_sub, mul_assoc, sheetTwistPhase_mul_exp_areaTwist_eq_one, mul_one]

def latticeDiskTubeMap (g : GluingData) (c : ℂ) (y : ComplexTwoSpace) : ComplexTwoSpace := (conj y.1, g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - c))))

theorem exp_add_one_ne_zero {w : ℂ} (h : ‖w‖ < 1) : exp w + 1 ≠ 0 := by
  intro h0
  have h1 : exp w = exp (π * I) := by rw [exp_pi_mul_I]; linear_combination h0
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have him : w.im = π + n * (2 * π) := by
    rw [hn]; simp
  have hw : |w.im| < 1 := lt_of_le_of_lt (abs_im_le_norm w) h
  have hpi := Real.pi_gt_three
  rw [him] at hw
  rcases le_or_gt 0 n with hn0 | hn0
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    have : π + n * (2 * π) ≥ π := by nlinarith
    rw [abs_lt] at hw; linarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    have : π + n * (2 * π) ≤ -π := by nlinarith
    rw [abs_lt] at hw; linarith

theorem exists_local_extendedCoverCoords_horizontalNeg (hS : g.NormalizedTubeChartProperties) (hT : g.TopologicalProperties) (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) (hmA : a.2 ∈ g.middleDomain)
    (ha1 : a.1 = (.middle, false)) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (j k : ℤ) (ha2 : g.normalizedTubeChart .horizontalNeg p = a.2)
    (hn : ‖y.2 - g.torusLattice j k‖ < 1) (hp2 : p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))))
    (hy1 : y.1 = conj p.1) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasExtendedCoverCoords y' (a.1, φ y') := by
  set c := g.torusLattice j k with hc
  have hpsi : latticeDiskTubeMap g c y = p := by
    rw [latticeDiskTubeMap, hy1, conj_conj, ← hp2]
  have hden : (2 * conj (localCoordAtOne (exp (y.2 - c))) + g.expNegDepth ^ 2 : ℂ) ≠ 0 := by
    intro h0
    have : p.2 = 0 := by rw [hp2, GluingData.horizontalNegBaseCoord, h0, div_zero]
    exact hp.1 this
  have hld : IsSmoothLocalDiffeomorphAt (latticeDiskTubeMap g c) y := by
    have h1 := isSmoothLocalDiffeomorphAt_conj_fst y
    have h2 := isSmoothLocalDiffeomorphAt_exp_sub_snd c y.2 (x := (conj y.1, y.2)) (by simp [Real.pi_pos])
    have h3 := isSmoothLocalDiffeomorphAt_localCoordAtOne_snd (x := (conj y.1, exp (y.2 - c))) (exp_add_one_ne_zero hn)
    have h4 := isSmoothLocalDiffeomorphAt_horizontalNegBaseCoord g (x := (conj y.1, localCoordAtOne (exp (y.2 - c)))) hden
    have h := isSmoothLocalDiffeomorphAt_comp h4 (isSmoothLocalDiffeomorphAt_comp h3 (isSmoothLocalDiffeomorphAt_comp h2 h1 rfl) rfl) rfl
    exact h
  refine ⟨g.normalizedTubeChart .horizontalNeg ∘ latticeDiskTubeMap g c, isSmoothLocalDiffeomorphAt_comp (hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalNeg p hp) hld hpsi, ?_, ?_⟩
  · simp [hpsi, ha2]
  · have hev := eventually_mem_normalizedTubeDomain_middleDomain hS hT (continuousAt_of_isSmoothLocalDiffeomorphAt hld) (by rw [hpsi]; exact hp) (by rw [hpsi, ha2]; exact hmA)
    have hev2 : ∀ᶠ y' in 𝓝 y, ‖y'.2 - c‖ < 1 :=
      (continuous_snd.sub continuous_const).norm.continuousAt.preimage_mem_nhds
        (isOpen_lt continuous_id continuous_const |>.mem_nhds hn)
    refine (hev.and hev2).mono fun y' hy' =>
      ⟨hy'.1.2, Or.inr ⟨ha1, latticeDiskTubeMap g c y', hy'.1.1, j, k, rfl, hy'.2, rfl, ?_⟩⟩
    simp [latticeDiskTubeMap]

theorem exists_local_extendedCoverCoords (hS : g.NormalizedTubeChartProperties) (hT : g.TopologicalProperties) (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) (h : g.HasExtendedCoverCoords y a) :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasExtendedCoverCoords y' (a.1, φ y') := by
  obtain ⟨hm, h⟩ := h
  rcases h with ⟨ha1, p, hp, j, ha2, hp2, hy1⟩ | ⟨ha1, p, hp, j, k, ha2, hn, hp2, hy1⟩
  · exact exists_local_extendedCoverCoords_horizontalDeck hS hT y a hm ha1 p hp j ha2 hp2 hy1
  · exact exists_local_extendedCoverCoords_horizontalNeg hS hT y a hm ha1 p hp j k ha2 hn hp2 hy1

end MonopoleEquations.ExtendedCoverCharts
