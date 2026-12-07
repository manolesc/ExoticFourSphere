import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.EndpointChartConstruction
open MonopoleEquations MonopoleEquations.BubbleGluing

open Classical in
def preimageChoice (S : Set ℂ) (Zf : ℂ → ℂ) (Z : ℂ) : ℂ := if h : ∃ z ∈ S, Zf z = Z then h.choose else 0

lemma preimageChoice_mem_and_apply_eq {S : Set ℂ} {Zf : ℂ → ℂ} {Z : ℂ} (h : ∃ z ∈ S, Zf z = Z) :
    preimageChoice S Zf Z ∈ S ∧ Zf (preimageChoice S Zf Z) = Z := by
  rw [preimageChoice, dif_pos h]; exact h.choose_spec

lemma preimageChoice_eq_of_injOn {S T : Set ℂ} {Zf : ℂ → ℂ} {Z z : ℂ} (hST : S ⊆ T) (hinj : InjOn Zf T)
    (h : ∃ z ∈ S, Zf z = Z) (hz : z ∈ T) (hZ : Zf z = Z) : preimageChoice S Zf Z = z := by
  obtain ⟨h1, h2⟩ := preimageChoice_mem_and_apply_eq h
  exact hinj (hST h1) hz (h2.trans hZ.symm)

lemma contDiffAt_preimageChoice {S T : Set ℂ} {Zf : ℂ → ℂ} {Z₀ : ℂ} (hST : S ⊆ T) (hT : IsOpen T)
    (hinj : InjOn Zf T) (hsm : ContDiffOn ℝ ∞ Zf T)
    (hex : ∀ᶠ Z in 𝓝 Z₀, ∃ z ∈ S, Zf z = Z)
    (hinv : (fderiv ℝ Zf (preimageChoice S Zf Z₀)).IsInvertible) :
    ContDiffAt ℝ ∞ (preimageChoice S Zf) Z₀ := by
  obtain ⟨h1, h2⟩ := preimageChoice_mem_and_apply_eq hex.self_of_nhds
  have hf : ContDiffAt ℝ ∞ Zf (preimageChoice S Zf Z₀) := hsm.contDiffAt (hT.mem_nhds (hST h1))
  obtain ⟨e, he⟩ := hinv
  have hf' : HasFDerivAt Zf (e : ℂ →L[ℝ] ℂ) (preimageChoice S Zf Z₀) := by
    rw [he]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hf' hn
  have hG := hf.to_localInverse hf' hn
  rw [h2] at hG
  refine hG.congr_of_eventuallyEq ?_
  have ht := hs.localInverse_tendsto
  rw [h2] at ht
  have hr := hs.eventually_right_inverse
  rw [h2] at hr
  filter_upwards [hex, hr, ht (hT.mem_nhds (hST h1))] with Z hZ hZr hZT
  exact preimageChoice_eq_of_injOn hST hinj hZ hZT hZr

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

lemma eq_of_coord_eq_of_secondComplexCoord_eq {x x' : RealFourSpace} (h0 : x 0 = x' 0) (h1 : x 1 = x' 1) (hz : secondComplexCoordinate x = secondComplexCoordinate x') : x = x' := by
  have h2 : x 2 = x' 2 := by simpa [secondComplexCoordinate, realFourSpaceToComplexPair] using congrArg Complex.re hz
  have h3 : x 3 = x' 3 := by simpa [secondComplexCoordinate, realFourSpaceToComplexPair] using congrArg Complex.im hz
  ext i; fin_cases i <;> assumption

lemma contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ (fun y : RealFourSpace => y i) := contDiff_piLp_apply 2

lemma abs_arctanSinh_lt (hgd : ArctanSinhProperties) {t N : ℝ} (ht : |t| < N) : |TubeModelGeometry.arctanSinh t| < TubeModelGeometry.arctanSinh N := by
  obtain ⟨-, hmono, hpt, -⟩ := hgd
  obtain ⟨h1, h2⟩ := abs_lt.mp ht
  rcases le_total 0 (TubeModelGeometry.arctanSinh t) with h | h
  · rw [abs_of_nonneg h]; exact hmono (by linarith)
  · rw [abs_of_nonpos h, ← (hpt t).1]; exact hmono (by linarith)

lemma prong_strip_bound_of_abs_lt (hgd : ArctanSinhProperties) {t N l mg CB L : ℝ} (hl : l = (L ^ 3)⁻¹) (hL : 1 ≤ L) (hN : 0 ≤ N)
    (hmg : mg ≤ CB) (hbig : CB * Real.exp N < L ^ 3) (ht : |t| < N) :
    |2 * (TubeModelGeometry.arctanSinh t / l)| < π / l - mg := by
  have hL3 : 0 < L ^ 3 := by positivity
  have hl0 : 0 < l := by rw [hl]; positivity
  have hgN := ((hgd.2.2.1 N).2.2.2.2 hN).1
  have hgt := abs_arctanSinh_lt hgd ht
  have hE : Real.exp N * Real.exp (-N) = 1 := by rw [← Real.exp_add]; simp
  have hCl : CB * l < Real.exp (-N) := by
    rw [hl, ← div_eq_mul_inv, div_lt_iff₀ hL3]
    calc CB = CB * Real.exp N * Real.exp (-N) := by rw [mul_assoc, hE, mul_one]
      _ < L ^ 3 * Real.exp (-N) := mul_lt_mul_of_pos_right hbig (Real.exp_pos _)
      _ = Real.exp (-N) * L ^ 3 := mul_comm _ _
  have hml : mg * l ≤ CB * l := mul_le_mul_of_nonneg_right hmg hl0.le
  have key : 2 * |TubeModelGeometry.arctanSinh t| < π - mg * l := by linarith [Real.exp_pos (-N)]
  rw [abs_mul, abs_div, abs_of_pos hl0, abs_two]
  calc 2 * (|TubeModelGeometry.arctanSinh t| / l) = (2 * |TubeModelGeometry.arctanSinh t|) / l := by ring
    _ < (π - mg * l) / l := div_lt_div_of_pos_right key hl0
    _ = π / l - mg := by field_simp

lemma add_rpow_lt_mul_sub_arctanSinh_div_pi (hgd : ArctanSinhProperties) {A L N M X t : ℝ} (hA : 0 ≤ A) (hM : 2 * L ≤ M) (hL : 0 < L) (ht : t < N)
    (hN : 0 ≤ N) (hX : A + L ^ (1 / 16 : ℝ) ≤ X) (hXE : X * Real.exp N ≤ L / 10 ^ 8) :
    A + L ^ (1 / 16 : ℝ) < M * (1 / 2 - TubeModelGeometry.arctanSinh t / π) := by
  have hgN := ((hgd.2.2.1 N).2.2.2.2 hN).1
  have hgt : TubeModelGeometry.arctanSinh t < TubeModelGeometry.arctanSinh N := hgd.2.1 ht
  have hE : Real.exp N * Real.exp (-N) = 1 := by rw [← Real.exp_add]; simp
  have hq : Real.exp (-N) < π / 2 - TubeModelGeometry.arctanSinh t := by linarith
  have hX0 : 0 ≤ X := by have := Real.rpow_nonneg hL.le (1 / 16 : ℝ); linarith
  have hXb : X ≤ L / 10 ^ 8 * Real.exp (-N) := by
    calc X = X * Real.exp N * Real.exp (-N) := by rw [mul_assoc, hE, mul_one]
      _ ≤ L / 10 ^ 8 * Real.exp (-N) := mul_le_mul_of_nonneg_right hXE (Real.exp_pos _).le
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have heq : M * (1 / 2 - TubeModelGeometry.arctanSinh t / π) = M * (π / 2 - TubeModelGeometry.arctanSinh t) / π := by field_simp
  rw [heq, lt_div_iff₀ Real.pi_pos]
  have h1 : 2 * L * Real.exp (-N) < M * (π / 2 - TubeModelGeometry.arctanSinh t) := by
    have := Real.exp_pos (-N)
    calc 2 * L * Real.exp (-N) < 2 * L * (π / 2 - TubeModelGeometry.arctanSinh t) := mul_lt_mul_of_pos_left hq (by linarith)
      _ ≤ M * (π / 2 - TubeModelGeometry.arctanSinh t) := mul_le_mul_of_nonneg_right hM (by linarith)
  have h2 : X * π ≤ 4 * (L / 10 ^ 8 * Real.exp (-N)) := by nlinarith
  have h3 : 0 < L * Real.exp (-N) := mul_pos hL (Real.exp_pos _)
  nlinarith

end MonopoleEquations.EndpointChartConstruction
