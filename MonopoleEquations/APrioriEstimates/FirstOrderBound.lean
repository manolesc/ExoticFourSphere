import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

section
variable {W W' W'' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

structure FirstOrderBoundAt (g : RealFourSpace → W) (x : RealFourSpace) (C : ℝ) : Prop where
  differentiableAt : DifferentiableAt ℝ g x
  norm_le : ‖g x‖ ≤ C
  norm_fderiv_le : ‖fderiv ℝ g x‖ ≤ C

variable {g h : RealFourSpace → W} {x : RealFourSpace} {C D : ℝ}

theorem FirstOrderBoundAt.nonneg (hg : FirstOrderBoundAt g x C) : 0 ≤ C := (norm_nonneg _).trans hg.norm_le

theorem FirstOrderBoundAt.mono (hg : FirstOrderBoundAt g x C) (h : C ≤ D) : FirstOrderBoundAt g x D := ⟨hg.differentiableAt, hg.norm_le.trans h, hg.norm_fderiv_le.trans h⟩

theorem FirstOrderBoundAt.congr_of_eventuallyEq (hg : FirstOrderBoundAt g x C) (hgh : g =ᶠ[𝓝 x] h) : FirstOrderBoundAt h x C :=
  ⟨hg.differentiableAt.congr_of_eventuallyEq hgh.symm, by rw [← hgh.eq_of_nhds]; exact hg.norm_le,
    by rw [← hgh.fderiv_eq]; exact hg.norm_fderiv_le⟩

theorem FirstOrderBoundAt.const (w : W) (hw : ‖w‖ ≤ C) : FirstOrderBoundAt (fun _ => w) x C :=
  ⟨differentiableAt_const _, hw, by simpa using (norm_nonneg w).trans hw⟩

theorem FirstOrderBoundAt.add (hg : FirstOrderBoundAt g x C) (hh : FirstOrderBoundAt h x D) : FirstOrderBoundAt (fun y => g y + h y) x (C + D) := by
  refine ⟨hg.differentiableAt.add hh.differentiableAt, (norm_add_le _ _).trans (add_le_add hg.norm_le hh.norm_le), ?_⟩
  have hd : HasFDerivAt (fun y => g y + h y) (fderiv ℝ g x + fderiv ℝ h x) x :=
    hg.differentiableAt.hasFDerivAt.add hh.differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  exact (norm_add_le _ _).trans (add_le_add hg.norm_fderiv_le hh.norm_fderiv_le)

theorem FirstOrderBoundAt.sub (hg : FirstOrderBoundAt g x C) (hh : FirstOrderBoundAt h x D) : FirstOrderBoundAt (fun y => g y - h y) x (C + D) := by
  refine ⟨hg.differentiableAt.sub hh.differentiableAt, (norm_sub_le _ _).trans (add_le_add hg.norm_le hh.norm_le), ?_⟩
  have hd : HasFDerivAt (fun y => g y - h y) (fderiv ℝ g x - fderiv ℝ h x) x :=
    hg.differentiableAt.hasFDerivAt.sub hh.differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  exact (norm_sub_le _ _).trans (add_le_add hg.norm_fderiv_le hh.norm_fderiv_le)

theorem FirstOrderBoundAt.neg (hg : FirstOrderBoundAt g x C) : FirstOrderBoundAt (fun y => -g y) x C := by
  refine ⟨hg.differentiableAt.neg, by simpa using hg.norm_le, ?_⟩
  have hd : HasFDerivAt (fun y => -g y) (-fderiv ℝ g x) x := hg.differentiableAt.hasFDerivAt.neg
  rw [hd.fderiv, norm_neg]; exact hg.norm_fderiv_le

theorem FirstOrderBoundAt.continuousLinearMap_comp (L : W →L[ℝ] W') (hg : FirstOrderBoundAt g x C) : FirstOrderBoundAt (fun y => L (g y)) x (‖L‖ * C) := by
  refine ⟨(L.differentiableAt.comp x hg.differentiableAt : _), (L.le_opNorm _).trans (by gcongr; exact hg.norm_le), ?_⟩
  have hd : HasFDerivAt (fun y => L (g y)) (L.comp (fderiv ℝ g x)) x :=
    L.hasFDerivAt.comp x hg.differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  exact (L.opNorm_comp_le _).trans (by gcongr; exact hg.norm_fderiv_le)

theorem FirstOrderBoundAt.continuousLinearMap_apply {c : RealFourSpace → (W →L[ℝ] W')} {u : RealFourSpace → W} (hc : FirstOrderBoundAt c x C) (hu : FirstOrderBoundAt u x D) :
    FirstOrderBoundAt (fun y => c y (u y)) x (2 * C * D) := by
  have hC := hc.nonneg; have hD := hu.nonneg
  refine ⟨hc.differentiableAt.clm_apply hu.differentiableAt, ((c x).le_opNorm _).trans ?_, ?_⟩
  · calc ‖c x‖ * ‖u x‖ ≤ C * D := mul_le_mul hc.norm_le hu.norm_le (norm_nonneg _) hC
      _ ≤ 2 * C * D := by nlinarith [mul_nonneg hC hD]
  rw [fderiv_clm_apply hc.differentiableAt hu.differentiableAt]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(c x).comp (fderiv ℝ u x)‖ ≤ C * D :=
    ((c x).opNorm_comp_le _).trans (mul_le_mul hc.norm_le hu.norm_fderiv_le (norm_nonneg _) hC)
  have h2 : ‖(fderiv ℝ c x).flip (u x)‖ ≤ C * D := by
    refine (((fderiv ℝ c x).flip).le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul hc.norm_fderiv_le hu.norm_le (norm_nonneg _) hC
  linarith

theorem FirstOrderBoundAt.smul {φ : RealFourSpace → ℝ} (hφ : FirstOrderBoundAt φ x C) (hg : FirstOrderBoundAt g x D) :
    FirstOrderBoundAt (fun y => φ y • g y) x (2 * C * D) := by
  have hC := hφ.nonneg; have hD := hg.nonneg
  refine ⟨hφ.differentiableAt.smul hg.differentiableAt, ?_, ?_⟩
  · rw [norm_smul]
    calc ‖φ x‖ * ‖g x‖ ≤ C * D := mul_le_mul hφ.norm_le hg.norm_le (norm_nonneg _) hC
      _ ≤ 2 * C * D := by nlinarith [mul_nonneg hC hD]
  have hd : HasFDerivAt (fun y => φ y • g y)
      (φ x • fderiv ℝ g x + (fderiv ℝ φ x).smulRight (g x)) x :=
    hφ.differentiableAt.hasFDerivAt.smul hg.differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖φ x • fderiv ℝ g x‖ ≤ C * D := by
    rw [norm_smul]; exact mul_le_mul hφ.norm_le hg.norm_fderiv_le (norm_nonneg _) hC
  have h2 : ‖(fderiv ℝ φ x).smulRight (g x)‖ ≤ C * D := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul hφ.norm_fderiv_le hg.norm_le (norm_nonneg _) hC
  linarith

theorem FirstOrderBoundAt.const_smul (a : ℝ) (hg : FirstOrderBoundAt g x C) : FirstOrderBoundAt (fun y => a • g y) x (|a| * C) := by
  have := hg.continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ W)
  refine this.mono ?_
  gcongr
  · exact hg.nonneg
  · exact (norm_smul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg a))

theorem FirstOrderBoundAt.sum {ι : Type*} (s : Finset ι) {G : ι → RealFourSpace → W} {Cs : ι → ℝ} (hG : ∀ i ∈ s, FirstOrderBoundAt (G i) x (Cs i)) :
    FirstOrderBoundAt (fun y => ∑ i ∈ s, G i y) x (∑ i ∈ s, Cs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FirstOrderBoundAt.const (x := x) (0 : W) (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self a s)).add (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))

theorem FirstOrderBoundAt.pi {ι : Type*} [Fintype ι] {G : ι → RealFourSpace → W} (hG : ∀ i, FirstOrderBoundAt (G i) x C) (hC : 0 ≤ C) :
    FirstOrderBoundAt (fun y i => G i y) x C := by
  refine ⟨differentiableAt_pi.2 fun i => (hG i).differentiableAt, (pi_norm_le_iff_of_nonneg hC).2 fun i => (hG i).norm_le, ?_⟩
  rw [(hasFDerivAt_pi.2 fun i => (hG i).differentiableAt.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun v => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    exact ((fderiv ℝ (G i) x).le_opNorm v).trans (by gcongr; exact (hG i).norm_fderiv_le)

end

section
variable {ι : Type*} {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

def UniformFirstOrderBound (S : ι → RealFourSpace → Prop) (q : ι → RealFourSpace → W) : Prop := ∃ C, ∀ d x, S d x → FirstOrderBoundAt (q d) x C

variable {S : ι → RealFourSpace → Prop} {q r : ι → RealFourSpace → W}

theorem UniformFirstOrderBound.add (hq : UniformFirstOrderBound S q) (hr : UniformFirstOrderBound S r) : UniformFirstOrderBound S fun d y => q d y + r d y := by
  obtain ⟨C, hC⟩ := hq; obtain ⟨D, hD⟩ := hr
  exact ⟨C + D, fun d x h => (hC d x h).add (hD d x h)⟩

theorem UniformFirstOrderBound.sub (hq : UniformFirstOrderBound S q) (hr : UniformFirstOrderBound S r) : UniformFirstOrderBound S fun d y => q d y - r d y := by
  obtain ⟨C, hC⟩ := hq; obtain ⟨D, hD⟩ := hr
  exact ⟨C + D, fun d x h => (hC d x h).sub (hD d x h)⟩

theorem UniformFirstOrderBound.neg (hq : UniformFirstOrderBound S q) : UniformFirstOrderBound S fun d y => -q d y := by
  obtain ⟨C, hC⟩ := hq
  exact ⟨C, fun d x h => (hC d x h).neg⟩

theorem UniformFirstOrderBound.continuousLinearMap_comp (L : W →L[ℝ] W') (hq : UniformFirstOrderBound S q) : UniformFirstOrderBound S fun d y => L (q d y) := by
  obtain ⟨C, hC⟩ := hq
  exact ⟨‖L‖ * C, fun d x h => (hC d x h).continuousLinearMap_comp L⟩

theorem UniformFirstOrderBound.const (w : W) : UniformFirstOrderBound S fun _ _ => w :=
  ⟨‖w‖, fun _ _ _ => FirstOrderBoundAt.const w le_rfl⟩

theorem UniformFirstOrderBound.continuousLinearMap_apply {c : ι → RealFourSpace → (W →L[ℝ] W')} {u : ι → RealFourSpace → W} (hc : UniformFirstOrderBound S c) (hu : UniformFirstOrderBound S u) :
    UniformFirstOrderBound S fun d y => c d y (u d y) := by
  obtain ⟨C, hC⟩ := hc; obtain ⟨D, hD⟩ := hu
  exact ⟨2 * C * D, fun d x h => (hC d x h).continuousLinearMap_apply (hD d x h)⟩

theorem UniformFirstOrderBound.smul {φ : ι → RealFourSpace → ℝ} (hφ : UniformFirstOrderBound S φ) (hq : UniformFirstOrderBound S q) : UniformFirstOrderBound S fun d y => φ d y • q d y := by
  obtain ⟨C, hC⟩ := hφ; obtain ⟨D, hD⟩ := hq
  exact ⟨2 * C * D, fun d x h => (hC d x h).smul (hD d x h)⟩

theorem UniformFirstOrderBound.const_smul (a : ℝ) (hq : UniformFirstOrderBound S q) : UniformFirstOrderBound S fun d y => a • q d y := by
  obtain ⟨C, hC⟩ := hq
  exact ⟨|a| * C, fun d x h => (hC d x h).const_smul a⟩

theorem UniformFirstOrderBound.sum {κ : Type*} (s : Finset κ) {G : κ → ι → RealFourSpace → W} (hG : ∀ i ∈ s, UniformFirstOrderBound S (G i)) :
    UniformFirstOrderBound S fun d y => ∑ i ∈ s, G i d y := by
  classical
  have hG' : ∀ i, ∃ C, i ∈ s → ∀ d x, S d x → FirstOrderBoundAt (G i d) x C := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := hG i hi; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hG'
  exact ⟨∑ i ∈ s, C i, fun d x h => FirstOrderBoundAt.sum s fun i hi => hC i hi d x h⟩

theorem UniformFirstOrderBound.pi {κ : Type*} [Fintype κ] {G : κ → ι → RealFourSpace → W} (hG : ∀ i, UniformFirstOrderBound S (G i)) :
    UniformFirstOrderBound S fun d y i => G i d y := by
  choose C hC using hG
  refine ⟨∑ i, |C i|, fun d x h => FirstOrderBoundAt.pi (fun i => (hC i d x h).mono ?_) (by positivity)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

theorem UniformFirstOrderBound.congr_of_forall_eventuallyEq (hq : UniformFirstOrderBound S q) (h : ∀ d x, S d x → q d =ᶠ[𝓝 x] r d) : UniformFirstOrderBound S r := by
  obtain ⟨C, hC⟩ := hq
  exact ⟨C, fun d x hx => (hC d x hx).congr_of_eventuallyEq (h d x hx)⟩

theorem UniformFirstOrderBound.congr_of_eq (hq : UniformFirstOrderBound S q) (h : q = r) : UniformFirstOrderBound S r := h ▸ hq

theorem UniformFirstOrderBound.toLp {κ : Type*} [Fintype κ] {G : κ → ι → RealFourSpace → W} (hG : ∀ i, UniformFirstOrderBound S (G i)) :
    UniformFirstOrderBound S fun d y => (WithLp.toLp 2 fun i => G i d y : PiLp 2 fun _ : κ => W) :=
  (UniformFirstOrderBound.pi hG).continuousLinearMap_comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => W)).symm.toContinuousLinearMap

theorem UniformFirstOrderBound.apply {κ : Type*} [Fintype κ] {G : ι → RealFourSpace → PiLp 2 fun _ : κ => W} (hG : UniformFirstOrderBound S G) (i : κ) :
    UniformFirstOrderBound S fun d y => G d y i :=
  hG.continuousLinearMap_comp (PiLp.proj 2 (fun _ : κ => W) i)

theorem UniformFirstOrderBound.exists_norm_le (hq : UniformFirstOrderBound S q) : ∃ C, ∀ d x, S d x → ‖q d x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hq; exact ⟨C, fun d x h => (hC d x h).norm_le⟩

end

end MonopoleEquations.LocalSupremumBound
