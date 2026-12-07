import MonopoleEquations.CollarDepthCharts.PiecewiseDepthOpenRegions
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem contDiffAt_piecewiseDepth {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} (H : DepthConditions c g) (hbe : IsAdmissibleBaseDepth c g be) {z : ℂ}
    (hz : z ∈ g.cuspComplement) : ContDiffAt ℝ ∞ (piecewiseDepth c g) z := by
  have hL : 0 < g.depth := by linarith [H.cutoffProfileProperties.depth_ge]
  rcases hbe.mem_sheetRegion_or_mem_latticeDiskRegion z hz with ⟨j, hj⟩ | ⟨j, k, hjk⟩
  · have hev : piecewiseDepth c g =ᶠ[𝓝 z] fun y => horizontalPosDepth c g (exp (y - j * g.depth)) :=
      Filter.eventually_of_mem ((isOpen_sheetRegion g hL j).mem_nhds hj) fun y hy => piecewiseDepth_eq_of_mem_sheetRegion H hy
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y - j * g.depth) z := contDiffAt_id.sub contDiffAt_const
    have h2 := ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt (x := z - j * g.depth)).comp z h1
    have h3 := (contDiffAt_horizontalPosDepth c H.cutoffProfileProperties (exp_ne_zero (z - j * g.depth)) hj.2.2).comp z h2
    exact h3.congr_of_eventuallyEq hev
  · have hev : piecewiseDepth c g =ᶠ[𝓝 z] fun y => horizontalNegDepth c g (y - g.torusLattice j k) :=
      Filter.eventually_of_mem ((isOpen_latticeDiskRegion g hL hbe.isOpen_cuspComplement j k).mem_nhds hjk) fun y hy => piecewiseDepth_eq_of_mem_latticeDiskRegion H hy
    obtain ⟨-, hv0, -, hW⟩ := ne_zero_of_mem_cuspComplement_of_norm_sub_lt hL hjk.1 hjk.2.1
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y - g.torusLattice j k) z := contDiffAt_id.sub contDiffAt_const
    have h3 := (contDiffAt_horizontalNegDepth c H.cutoffProfileProperties hv0 hjk.2.2.2 hW).comp z h1
    exact h3.congr_of_eventuallyEq hev

theorem add_torusLattice_mem_sheetRegion {g : GluingData} {z : ℂ} {j' : ℤ} (hz : z ∈ g.sheetRegion j') (j k : ℤ) :
    z + g.torusLattice j k ∈ g.sheetRegion (j' + j) ∧
      exp (z + g.torusLattice j k - ((j' + j : ℤ) : ℂ) * g.depth) = exp (z - j' * g.depth) := by
  have he : exp (z + g.torusLattice j k - ((j' + j : ℤ) : ℂ) * g.depth) = exp (z - j' * g.depth) := by
    have : z + g.torusLattice j k - ((j' + j : ℤ) : ℂ) * g.depth = (z - j' * g.depth) + k * (2 * π * I) := by
      simp [GluingData.torusLattice]; ring
    rw [this, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre : (z + g.torusLattice j k).re - ((j' + j : ℤ) : ℝ) * g.depth = z.re - j' * g.depth := by
    rw [add_re, torusLattice_re]; push_cast; ring
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · rw [hre]; exact hz.1
  · rw [he]; exact hz.2.1
  · rw [he]; exact hz.2.2

theorem add_torusLattice_mem_latticeDiskRegion {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} (hbe : IsAdmissibleBaseDepth c g be) {z : ℂ} {j' k' : ℤ}
    (hz : z ∈ g.latticeDiskRegion j' k') (j k : ℤ) :
    z + g.torusLattice j k ∈ g.latticeDiskRegion (j' + j) (k' + k) ∧ z + g.torusLattice j k - g.torusLattice (j' + j) (k' + k) = z - g.torusLattice j' k' := by
  have e : z + g.torusLattice j k - g.torusLattice (j' + j) (k' + k) = z - g.torusLattice j' k' := by
    simp [GluingData.torusLattice]; ring
  refine ⟨⟨(hbe.add_torusLattice j k z hz.1).1, ?_, ?_, ?_⟩, e⟩
  · rw [e]; exact hz.2.1
  · rw [e]; exact hz.2.2.1
  · rw [e]; exact hz.2.2.2

theorem piecewiseDepth_add_torusLattice {c : ConstantChoice} {g : GluingData} {be : ℂ → ℝ} (H : DepthConditions c g) (hbe : IsAdmissibleBaseDepth c g be) {z : ℂ}
    (hz : z ∈ g.cuspComplement) (j k : ℤ) : piecewiseDepth c g (z + g.torusLattice j k) = piecewiseDepth c g z := by
  rcases hbe.mem_sheetRegion_or_mem_latticeDiskRegion z hz with ⟨j', hj⟩ | ⟨j', k', hjk⟩
  · obtain ⟨hm, he⟩ := add_torusLattice_mem_sheetRegion hj j k
    rw [piecewiseDepth_eq_of_mem_sheetRegion H hm, he, piecewiseDepth_eq_of_mem_sheetRegion H hj]
  · obtain ⟨hm, he⟩ := add_torusLattice_mem_latticeDiskRegion hbe hjk j k
    rw [piecewiseDepth_eq_of_mem_latticeDiskRegion H hm, he, piecewiseDepth_eq_of_mem_latticeDiskRegion H hjk]

end MonopoleEquations.PiecewiseDepth
