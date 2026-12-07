import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularDifferentialSublevel
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.LevelSetOrientation
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexZeroDifferentialMatrix
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.BlockFrameChangeSign
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.FlowDerivative
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

local instance {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] :
    CoeFun (ContinuousTangentOrientation k N) fun _ => (x : N) → Orientation ℝ (TangentSpace (𝓡 k) x) (Fin k) :=
  ⟨ContinuousTangentOrientation.toFun⟩

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] (S : GradientSlabData (𝓡 (n + 1)) M)

lemma flow_eq_comp (t : ℝ) : S.cutoffFlow t = (fun p : ℝ × M => S.cutoffFlow p.1 p.2) ∘ fun x => (t, x) := rfl

lemma mdifferentiableAt_flow (t : ℝ) (x : M) : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x :=
  (S.contMDiff_cutoffFlow t x).mdifferentiableAt (by simp)

lemma mfderiv_flow_injective (t : ℝ) (x : M) : Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x) := by
  have hcomp : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (-t) ∘ S.cutoffFlow t) x =
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (-t)) (S.cutoffFlow t x)).comp (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x) :=
    mfderiv_comp x (S.mdifferentiableAt_flow (-t) _) (S.mdifferentiableAt_flow t x)
  have hid : S.cutoffFlow (-t) ∘ S.cutoffFlow t = id := funext fun y => S.flow_neg_flow t y
  rw [hid, mfderiv_id] at hcomp
  intro v w h
  have hv := congrArg (fun φ : TangentSpace (𝓡 (n + 1)) x →L[ℝ] TangentSpace (𝓡 (n + 1)) x => φ v) hcomp
  have hw := congrArg (fun φ : TangentSpace (𝓡 (n + 1)) x →L[ℝ] TangentSpace (𝓡 (n + 1)) x => φ w) hcomp
  simp only [ContinuousLinearMap.coe_id', id_eq] at hv hw
  rw [hv, hw]
  show mfderiv _ _ (S.cutoffFlow (-t)) (S.cutoffFlow t x) (mfderiv _ _ (S.cutoffFlow t) x v) = mfderiv _ _ (S.cutoffFlow (-t)) (S.cutoffFlow t x) (mfderiv _ _ (S.cutoffFlow t) x w)
  rw [h]

lemma continuous_mfderiv_flow (x : M) (v : TangentSpace (𝓡 (n + 1)) x) :
    Continuous fun t : ℝ => (⟨S.cutoffFlow t x, mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x v⟩ : TangentBundle (𝓡 (n + 1)) M) := by
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) 1 (fun p : ℝ × M => S.cutoffFlow p.1 p.2) := S.contMDiff_uncurry_flow.of_le (by simp)
  have hcont := hΘ.continuous_tangentMap le_rfl
  let sec : ℝ → TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (ℝ × M) := fun t => ⟨(t, x), (0, v)⟩
  have hchart : ∀ t t₀ : ℝ, achart (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t, x) : ℝ × M) =
      achart (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t₀, x) : ℝ × M) := by
    intro t t₀
    apply Subtype.ext
    simp only [achart_def, prodChartedSpace_chartAt, chartAt_self_eq]
  have hsec : Continuous sec := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let e := trivializationAt (ℝ × EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 (n + 1)))) ((t₀, x) : ℝ × M)
    have hmem : ∀ t, sec t ∈ e.source := fun t => by
      rw [TangentBundle.trivializationAt_source]
      show ((t, x) : ℝ × M) ∈ (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t₀, x) : ℝ × M)).source
      simp only [prodChartedSpace_chartAt, chartAt_self_eq, OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
        mem_prod, mem_univ, true_and]
      exact mem_chart_source _ x
    rw [ContinuousAt, e.tendsto_nhds_iff (hmem t₀)]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt, ?_⟩
    have hconst : ∀ t, (e (sec t)).2 = (e (sec t₀)).2 := by
      intro t
      have hb : ∀ s : ℝ, ((s, x) : ℝ × M) ∈ (tangentBundleCore (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (ℝ × M)).toFiberBundleCore.baseSet
          (achart (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t₀, x) : ℝ × M)) := fun s => by
        rw [← hchart s t₀]; exact mem_chart_source _ _
      dsimp only [e, sec]
      rw [TangentBundle.trivializationAt_eq_localTriv, FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_apply]
      have hi : (tangentBundleCore (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (ℝ × M)).toFiberBundleCore.indexAt ((t, x) : ℝ × M) =
          achart (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t₀, x) : ℝ × M) := hchart t t₀
      have hi₀ : (tangentBundleCore (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (ℝ × M)).toFiberBundleCore.indexAt ((t₀, x) : ℝ × M) =
          achart (ModelProd ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((t₀, x) : ℝ × M) := rfl
      rw [hi, hi₀]
      dsimp only
      rw [(tangentBundleCore _ (ℝ × M)).toFiberBundleCore.coordChange_self _ _ (hb t),
        (tangentBundleCore _ (ℝ × M)).toFiberBundleCore.coordChange_self _ _ (hb t₀)]
    simp only [hconst]
    exact tendsto_const_nhds
  have heq : ∀ t, tangentMap (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) (fun p : ℝ × M => S.cutoffFlow p.1 p.2) (sec t) =
      ⟨S.cutoffFlow t x, mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x v⟩ := by
    intro t
    rw [tangentMap]
    congr 1
    have hf : MDifferentiableAt (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (fun y : M => ((t, y) : ℝ × M)) x :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    conv_rhs => rw [S.flow_eq_comp t, mfderiv_comp x (hΘ.mdifferentiableAt one_ne_zero) hf, mfderiv_prod_right]
    rfl
  have := hcont.comp hsec
  exact (continuous_congr heq).1 this

theorem frameSign_mfderiv_flow (oW : ContinuousTangentOrientation (n + 1) M) (x : M) (f : Fin (n + 1) → TangentSpace (𝓡 (n + 1)) x)
    (hf : (tangentBasis x).det f ≠ 0) (t : ℝ) :
    frameSign (tangentBasis (S.cutoffFlow t x)) (oW (S.cutoffFlow t x)) (fun i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x (f i)) =
      frameSign (tangentBasis x) (oW x) f := by
  have hli : LinearIndependent ℝ f := ((Module.Basis.is_basis_iff_det (tangentBasis x)).2 (isUnit_iff_ne_zero.2 hf)).1
  have hnd : ∀ s : ℝ, (tangentBasis (S.cutoffFlow s x)).det (fun i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow s) x (f i)) ≠ 0 := by
    intro s
    have hli' : LinearIndependent ℝ (fun i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow s) x (f i)) :=
      hli.map' (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow s) x).toLinearMap (LinearMap.ker_eq_bot.2 (S.mfderiv_flow_injective s x))
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow s) x (f i)) :=
      (hli'.span_eq_top_of_card_eq_finrank' (by simp [finrank_tangentSpace])).ge
    exact ((Module.Basis.is_basis_iff_det (tangentBasis _)).1 ⟨hli', top_le_iff.1 hsp⟩).ne_zero
  have key := ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameOrientationSign.frameSign_eq_of_isPreconnected (o := oW) isPreconnected_univ (γ := fun s : ℝ => S.cutoffFlow s x)
    ((S.contMDiff_uncurry_flow.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun s i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow s) x (f i)) (fun i => (S.continuous_mfderiv_flow x (f i)).continuousOn)
    (fun s _ => hnd s) (mem_univ t) (mem_univ 0)
  rw [key]
  have h0 : ∀ φ : M → M, φ = id → frameSign (tangentBasis (φ x)) (oW (φ x)) (fun i => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) φ x (f i)) =
      frameSign (tangentBasis x) (oW x) f := by
    rintro φ rfl; simp only [mfderiv_id]; rfl
  exact h0 (S.cutoffFlow 0) (funext S.cutoffFlow_zero)

theorem mfderiv_flow_cutoffField (t : ℝ) (x : M) : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x (S.cutoffField x) = S.cutoffField (S.cutoffFlow t x) := by
  have hc : (fun s : ℝ => S.cutoffFlow (t + s) x) = S.cutoffFlow t ∘ fun s => S.cutoffFlow s x := funext fun s => by rw [S.cutoffFlow_add]; rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s : ℝ => S.cutoffFlow (t + s) x) 0
      ((mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) (S.cutoffFlow 0 x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (S.cutoffField (S.cutoffFlow 0 x)))) := by
    rw [hc]
    exact (S.mdifferentiableAt_flow t _).hasMFDerivAt.comp 0 (S.isMIntegralCurve_cutoffFlow x 0)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s : ℝ => S.cutoffFlow (t + s) x) 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (S.cutoffField (S.cutoffFlow (t + 0) x))).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0)) := by
    have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 :=
      mdifferentiableAt_const.add mdifferentiableAt_id
    exact (S.isMIntegralCurve_cutoffFlow x (t + 0)).comp 0 hadd.hasMFDerivAt
  have heq := h1.mfderiv.symm.trans h2.mfderiv
  have := DFunLike.congr_fun heq (1 : ℝ)
  change mfderiv _ _ (S.cutoffFlow t) (S.cutoffFlow 0 x) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.cutoffField (S.cutoffFlow 0 x)) =
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 (1 : ℝ)) • S.cutoffField (S.cutoffFlow (t + 0) x) at this
  simp only [one_apply_eq_self, one_smul] at this
  rw [show t + 0 = t from add_zero t] at this
  have key : ∀ y : M, y = x → ∀ c : ℝ, mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) y (S.cutoffField y) = c • S.cutoffField (S.cutoffFlow t x) →
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow t) x (S.cutoffField x) = c • S.cutoffField (S.cutoffFlow t x) := by
    rintro y rfl c h; exact h
  rw [key (S.cutoffFlow 0 x) (S.cutoffFlow_zero x) _ this]
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [show (fun s : ℝ => t + s) = (fun s : ℝ => s + t) from funext fun s => add_comm t s]
    erw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_id]
  rw [hd]
  exact one_smul _ _

namespace AdaptedChart

variable {S} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)

def coordinateFrameAt (c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) :
    Fin (n + 1) → TangentSpace (𝓡 (n + 1)) (Ψ.chart.symm c) := fun i =>
  mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c
    (Pi.single (Fin.cast finrank_euclideanSpace_fin.symm i) 1)

omit [T2Space M] in
lemma mdifferentiableAt_chart_symm {c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hc : c ∈ Ψ.chart.target) :
    MDifferentiableAt 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c :=
  ((Ψ.contMDiffOn_symm c hc).contMDiffAt (Ψ.chart.open_target.mem_nhds hc)).mdifferentiableAt (by simp)

omit [T2Space M] in
lemma mfderiv_chart_symm_injective {c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hc : c ∈ Ψ.chart.target) :
    Injective (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c) := by
  have h := Ψ.mdifferentiable.comp_symm_deriv hc
  intro v w hvw
  have hv := DFunLike.congr_fun h v
  have hw := DFunLike.congr_fun h w
  change mfderiv _ _ Ψ.chart (Ψ.chart.symm c) (mfderiv _ _ Ψ.chart.symm c v) = v at hv
  change mfderiv _ _ Ψ.chart (Ψ.chart.symm c) (mfderiv _ _ Ψ.chart.symm c w) = w at hw
  rw [← hv, ← hw, hvw]

omit [T2Space M] in
lemma det_mfderiv_chart_symm_ne_zero {c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hc : c ∈ Ψ.chart.target)
    (w : Fin (n + 1) → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
    (hw : LinearIndependent ℝ w) :
    (tangentBasis (Ψ.chart.symm c)).det
      (fun i => mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c (w i)) ≠ 0 := by
  have hli : LinearIndependent ℝ
      (fun i => mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c (w i)) :=
    hw.map' (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c).toLinearMap
      (LinearMap.ker_eq_bot.2 (Ψ.mfderiv_chart_symm_injective hc))
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i =>
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c (w i)) :=
    (hli.span_eq_top_of_card_eq_finrank' (by simp [finrank_tangentSpace])).ge
  exact ((Module.Basis.is_basis_iff_det (tangentBasis _)).1 ⟨hli, top_le_iff.1 hsp⟩).ne_zero

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] S in
lemma linearIndependent_single : LinearIndependent ℝ (fun i : Fin (n + 1) =>
    (Pi.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm i) (1 : ℝ) :
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))) := by
  have h := (Pi.basisFun ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))).linearIndependent
  have h2 := h.comp (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm) (Fin.cast_injective _)
  convert h2 using 1
  funext i; simp [Pi.basisFun_apply]

omit [T2Space M] in
theorem frameSign_chartFrameAt_eq_orientationSign (oW : ContinuousTangentOrientation (n + 1) M)
    {K : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hK : Convex ℝ K) (hball : K ⊆ Ψ.chart.target)
    (h0 : (0 : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) ∈ K)
    {c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hc : c ∈ K) :
    frameSign (tangentBasis (Ψ.chart.symm c)) (oW (Ψ.chart.symm c)) (Ψ.coordinateFrameAt c) = (Ψ.orientationSign oW : ℤ) := by
  have key := ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameOrientationSign.frameSign_eq_of_isPreconnected (o := oW)
    hK.isPreconnected (γ := fun c => Ψ.chart.symm c)
    ((Ψ.contMDiffOn_symm.continuousOn).mono hball) (fun c i => Ψ.coordinateFrameAt c i) (fun i => ?_)
    (fun c hc => Ψ.det_mfderiv_chart_symm_ne_zero (hball hc) _ linearIndependent_single) hc h0
  · rw [key, Ψ.orientationSign_eq_frameSign oW]
    have hsymm : Ψ.chart.symm 0 = p := by rw [← Ψ.apply_eq_zero, Ψ.chart.left_inv Ψ.mem_source]
    have hframe : ∀ i, Ψ.coordinateFrameAt 0 i = Ψ.coordinateFrame i := by
      intro i
      set L := (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose with hL
      have hLspec : (L : TangentSpace (𝓡 (n + 1)) p →L[ℝ]
          TangentSpace 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (Ψ.chart p)) =
          mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) Ψ.chart p :=
        (Ψ.isInvertible_mfderiv_chart Ψ.mem_source).choose_spec
      have hinv : ∀ v, L.symm v =
          mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm 0 v := by
        intro v
        apply L.injective
        rw [L.apply_symm_apply]
        have h := Ψ.mdifferentiable.comp_symm_deriv
          (show (0 : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) ∈ Ψ.chart.target from
            Ψ.apply_eq_zero ▸ Ψ.chart.map_source Ψ.mem_source)
        have hv := DFunLike.congr_fun h v
        rw [hsymm] at hv
        change mfderiv _ _ Ψ.chart p (mfderiv _ _ Ψ.chart.symm 0 v) = v at hv
        rw [← hLspec] at hv
        exact hv.symm
      show mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm 0 _ = L.symm _
      rw [hinv]
    have gen : ∀ (y : M) (hy : Ψ.chart.symm 0 = y) (g : Fin (n + 1) → TangentSpace (𝓡 (n + 1)) y),
        (∀ i, Ψ.coordinateFrameAt 0 i = g i) →
        frameSign (tangentBasis (Ψ.chart.symm 0)) (oW (Ψ.chart.symm 0)) (Ψ.coordinateFrameAt 0) = frameSign (tangentBasis y) (oW y) g := by
      rintro y rfl g hg; rw [show Ψ.coordinateFrameAt 0 = g from funext hg]
    exact gen p hsymm Ψ.coordinateFrame hframe
  · have hcont := (Ψ.contMDiffOn_symm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).continuousOn_tangentMapWithin le_rfl
      Ψ.chart.open_target.uniqueMDiffOn
    let e : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
      Pi.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm i) 1
    have hsec : Continuous fun c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) =>
        (⟨c, e⟩ : TangentBundle 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) := by
      have : (fun c : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) =>
          (⟨c, e⟩ : TangentBundle 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
            (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))) =
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))).symm ∘
            fun c => (c, e) := by
        funext c; rw [tangentBundleModelSpaceHomeomorph_coe_symm]; rfl
      rw [this]
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcomp := hcont.comp hsec.continuousOn (fun c hc => hball hc)
    refine hcomp.congr fun c hc => ?_
    show _ = tangentMapWithin 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1))
      Ψ.chart.symm Ψ.chart.target ⟨c, e⟩
    rw [tangentMapWithin]
    congr 1
    show Ψ.coordinateFrameAt c i = mfderivWithin 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1))
      Ψ.chart.symm Ψ.chart.target c e
    rw [mfderivWithin_eq_mfderiv (Ψ.chart.open_target.uniqueMDiffOn c (hball hc)) (Ψ.mdifferentiableAt_chart_symm (hball hc))]
    rfl

end AdaptedChart

section

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

omit S in
theorem frameSign_comp_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] (B : Module.Basis (Fin m) ℝ V)
    (o : Orientation ℝ V (Fin m)) (L : E ≃ₗ[ℝ] V) (e : Module.Basis (Fin m) ℝ E) (w : Fin m → E) :
    frameSign B o (L ∘ w) = frameSign B o (L ∘ e) * realSign (e.det w) := by
  have hdet : ∀ v, B.det v = B.det (e.map L) * (e.map L).det v := fun v => by
    have h := congrArg (fun (g : V [⋀^Fin m]→ₗ[ℝ] ℝ) => g v) (B.det.eq_smul_basis_det (e.map L))
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using h
  have hcoord : (e.map L).det (L ∘ w) = e.det w := by
    rw [Module.Basis.det_map]
    congr 1
    funext j; simp
  have hself : (e.map L).det (L ∘ e) = 1 := by
    rw [show (L ∘ e : Fin m → V) = ⇑(e.map L) from by funext i; simp, Module.Basis.det_self]
  unfold frameSign
  rw [hdet (L ∘ w), hdet (L ∘ e), hcoord, hself, mul_one, realSign_mul]
  ring

end

section

omit S

theorem det_comp_finRotate_pow {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} (B : Module.Basis (Fin (N + 1)) ℝ V)
    (f : Fin (N + 1) → V) (lam : ℕ) :
    B.det (f ∘ ⇑((finRotate (N + 1)) ^ lam)) = ((-1 : ℝ) ^ N) ^ lam * B.det f := by
  have h := AlternatingMap.map_perm B.det f ((finRotate (N + 1)) ^ lam)
  rw [h, map_pow, sign_finRotate, Nat.add_sub_cancel, Units.smul_def, zsmul_eq_mul]
  push_cast
  simp

theorem val_finRotate_pow_apply {N : ℕ} (lam : ℕ) (i : Fin (N + 1)) :
    ((((finRotate (N + 1)) ^ lam) i : Fin (N + 1)) : ℕ) = (i + lam) % (N + 1) := by
  induction lam with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
    rfl

end

section

omit S

variable {d : ℕ} (lam k : ℕ) (hk : lam + k = d)

def indexCoindexBasis : Module.Basis (Fin (lam + k)) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).reindex (finCongr hk).symm

lemma indexCoindexBasis_apply (i : Fin (lam + k)) : indexCoindexBasis lam k hk i = Pi.single (Fin.cast hk i) 1 := by
  simp [indexCoindexBasis, Module.Basis.reindex_apply, Pi.basisFun_apply]

lemma append_stableCoordEmbedding_unstableCoordEmbedding :
    Fin.append (fun j => stableCoordEmbedding lam k hk (EuclideanSpace.basisFun (Fin lam) ℝ j))
      (fun i => unstableCoordEmbedding lam k hk (EuclideanSpace.basisFun (Fin k) ℝ i)) = ⇑(indexCoindexBasis lam k hk) := by
  funext x
  rw [indexCoindexBasis_apply]
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rcases y with j | i
  · rw [finSumFinEquiv_apply_left, Fin.append_left]
    funext t
    by_cases ht : (t : ℕ) < lam
    · rw [stableCoordEmbedding_apply_of_lt lam k hk _ ht, EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
      congr 1
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_castAdd, eq_comm]
    · rw [stableCoordEmbedding_apply_of_le lam k hk _ (not_lt.1 ht), Pi.single_eq_of_ne]
      intro h; apply ht; rw [h]; simp
  · rw [finSumFinEquiv_apply_right, Fin.append_right]
    funext t
    by_cases ht : (t : ℕ) < lam
    · rw [unstableCoordEmbedding_apply_of_lt lam k hk _ ht, Pi.single_eq_of_ne]
      intro h; rw [h] at ht; simp at ht
    · rw [unstableCoordEmbedding_apply_of_le lam k hk _ (not_lt.1 ht), EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
      congr 1
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, eq_iff_iff]
      omega

theorem det_indexCoindexBasis_append (η : Fin k → EuclideanSpace ℝ (Fin k)) :
    (indexCoindexBasis lam k hk).det (Fin.append (fun j => stableCoordEmbedding lam k hk (EuclideanSpace.basisFun (Fin lam) ℝ j))
      (fun i => unstableCoordEmbedding lam k hk (η i))) = (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det η := by
  have h := ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameOrientationSign.det_append_comp_eq_mul_det (indexCoindexBasis lam k hk) (EuclideanSpace.basisFun (Fin lam) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (stableCoordEmbedding lam k hk).toLinearMap (unstableCoordEmbedding lam k hk).toLinearMap
    (⇑(EuclideanSpace.basisFun (Fin lam) ℝ).toBasis) η
  simp only [ContinuousLinearMap.coe_coe, Module.Basis.det_self, mul_one] at h
  rw [show (fun j => stableCoordEmbedding lam k hk (EuclideanSpace.basisFun (Fin lam) ℝ j)) =
      ⇑(stableCoordEmbedding lam k hk) ∘ ⇑(EuclideanSpace.basisFun (Fin lam) ℝ).toBasis
    from by funext j; simp, show (fun i => unstableCoordEmbedding lam k hk (η i)) = ⇑(unstableCoordEmbedding lam k hk) ∘ η from rfl, h]
  have hbase : Fin.append (⇑(stableCoordEmbedding lam k hk) ∘ ⇑(EuclideanSpace.basisFun (Fin lam) ℝ).toBasis)
      (⇑(unstableCoordEmbedding lam k hk) ∘ ⇑(EuclideanSpace.basisFun (Fin k) ℝ).toBasis) = ⇑(indexCoindexBasis lam k hk) := by
    rw [← append_stableCoordEmbedding_unstableCoordEmbedding]; rfl
  rw [hbase, Module.Basis.det_self, one_mul]

theorem det_vecCons_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} (B : Module.Basis (Fin (N + 1)) ℝ V) (a b : ℝ)
    (u : V) (v : Fin N → V) :
    B.det (Matrix.vecCons (a • u) (fun i => b • v i)) = a * b ^ N * B.det (Matrix.vecCons u v) := by
  have h := (B.det : MultilinearMap ℝ (fun _ : Fin (N + 1) => V) ℝ).map_smul_univ (Matrix.vecCons a fun _ => b) (Matrix.vecCons u v)
  have h1 : (fun i => Matrix.vecCons a (fun _ => b) i • Matrix.vecCons u v i) = Matrix.vecCons (a • u) (fun i => b • v i) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h1] at h
  rw [show (B.det : MultilinearMap ℝ (fun _ : Fin (N + 1) => V) ℝ) (Matrix.vecCons (a • u) fun i => b • v i) =
    B.det (Matrix.vecCons (a • u) fun i => b • v i) from rfl] at h
  rw [h, Fin.prod_univ_succ]
  simp [Finset.prod_const, smul_eq_mul]

end

section

omit S

theorem basisSign_stdSphereOrientation_eq_realSign_det {m : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    basisSign (tangentBasis u) (standardSphereOrientation m u) =
      realSign ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det
        (Matrix.vecCons (u : EuclideanSpace ℝ (Fin (m + 1)))
          (fun i => mfderiv (𝓡 m) (𝓡 (m + 1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u
            (tangentBasis u i)))) := by
  rw [basisSign_standardSphereOrientation,
    frameSign_eq_frameSign _ (modelTangentBasis (m + 1) (u : EuclideanSpace ℝ (Fin (m + 1))))]
  unfold frameSign
  rw [basisSign_orientation_eq_realSign_det, Module.Basis.det_self, realSign_of_pos one_pos, one_mul]
  rfl

end

section

omit S

variable {d : ℕ} (lam k : ℕ) (hk : lam + k = d)

lemma normalFormField_unstableCoordEmbedding (v : EuclideanSpace ℝ (Fin k)) : normalFormField lam (unstableCoordEmbedding lam k hk v) = unstableCoordEmbedding lam k hk v := by
  funext i
  rw [normalFormField_apply]
  by_cases hi : (i : ℕ) < lam
  · rw [unstableCoordEmbedding_apply_of_lt lam k hk v hi, mul_zero]
  · rw [normalFormSign, if_neg hi, one_mul]

lemma linearFlow_unstableCoordEmbedding (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    normalFormFlow lam t (unstableCoordEmbedding lam k hk v) = Real.exp t • unstableCoordEmbedding lam k hk v := by
  funext i
  rw [normalFormFlow_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < lam
  · rw [unstableCoordEmbedding_apply_of_lt lam k hk v hi, mul_zero, mul_zero]
  · rw [normalFormSign, if_neg hi, one_mul]

lemma det_vecCons_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} (B : Module.Basis (Fin (N + 1)) ℝ V) (v₀ : V)
    (g : Fin N → V) (c : Fin N → ℝ) :
    B.det (Matrix.vecCons v₀ (fun j => c j • v₀ + g j)) = B.det (Matrix.vecCons v₀ g) := by
  rw [B.det_apply, B.det_apply, ← Matrix.det_transpose, ← Matrix.det_transpose (B.toMatrix _)]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Matrix.vecCons 0 c) 0 rfl (fun i j => ?_)
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

end

omit [T2Space M] in
lemma frameSign_congr_det {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ} (B : Module.Basis (Fin N) ℝ V) (o : Orientation ℝ V (Fin N))
    {f g : Fin N → V} (h : B.det f = B.det g) : frameSign B o f = frameSign B o g := by
  unfold frameSign; rw [h]

omit [T2Space M] in
lemma vecCons_map {V W : Type*} {N : ℕ} (φ : V → W) (x : V) (g : Fin N → V) :
    Matrix.vecCons (φ x) (fun j => φ (g j)) = fun i => φ (Matrix.vecCons x g i) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem frameSign_mfderiv_levelProjection {b : ℝ} (hb : S.RegularInteriorLevel b) (hbwin : b ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (oW : ContinuousTangentOrientation (n + 1) M) {y₀ : M} (hy₀ : y₀ ∈ S.orbitsMeetingLevel b) (a : Fin n → TangentSpace (𝓡 (n + 1)) y₀)
    (hdet : (tangentBasis y₀).det (Matrix.vecCons (S.cutoffField y₀) a) ≠ 0) :
    frameSign (tangentBasis (S.cutoffFlow (S.crossingTime b y₀) y₀)) (oW (S.cutoffFlow (S.crossingTime b y₀) y₀))
        (Matrix.vecCons (S.vectorField (S.cutoffFlow (S.crossingTime b y₀) y₀)) (fun j => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) y₀ (a j))) =
      frameSign (tangentBasis y₀) (oW y₀) (Matrix.vecCons (S.cutoffField y₀) a) := by
  have hFz : S.heightFunction (S.cutoffFlow (S.crossingTime b y₀) y₀) = b := S.heightFunction_flow_crossingTime hy₀
  have hYz : S.cutoffField (S.cutoffFlow (S.crossingTime b y₀) y₀) = S.vectorField (S.cutoffFlow (S.crossingTime b y₀) y₀) := by rw [S.cutoffField_apply, hFz, S.cutoff_eq_one hbwin, one_smul]
  have hcol : ∀ j, mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) y₀ (a j) =
      (realMfderiv (𝓡 (n + 1)) (S.crossingTime b) y₀ (a j)) • S.cutoffField (S.cutoffFlow (S.crossingTime b y₀) y₀) + mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (S.crossingTime b y₀)) y₀ (a j) :=
    fun j => S.mfderiv_levelProjection_apply hb hy₀ (a j)
  rw [← hYz]
  rw [show (fun j => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) y₀ (a j)) =
      fun j => (realMfderiv (𝓡 (n + 1)) (S.crossingTime b) y₀ (a j)) • S.cutoffField (S.cutoffFlow (S.crossingTime b y₀) y₀) + mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (S.crossingTime b y₀)) y₀ (a j)
    from funext hcol]
  rw [frameSign_congr_det _ _ (det_vecCons_add_smul (tangentBasis (S.cutoffFlow (S.crossingTime b y₀) y₀)) (S.cutoffField (S.cutoffFlow (S.crossingTime b y₀) y₀))
    (fun j => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (S.crossingTime b y₀)) y₀ (a j)) (fun j => realMfderiv (𝓡 (n + 1)) (S.crossingTime b) y₀ (a j)))]
  have hYflow : S.cutoffField (S.cutoffFlow (S.crossingTime b y₀) y₀) = mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow (S.crossingTime b y₀)) y₀ (S.cutoffField y₀) := (S.mfderiv_flow_cutoffField _ _).symm
  rw [hYflow, vecCons_map]
  exact S.frameSign_mfderiv_flow oW y₀ _ hdet (S.crossingTime b y₀)

namespace AdaptedChart

variable {S} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)

def standardBasis : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
  (Pi.basisFun ℝ _).reindex (finCongr finrank_euclideanSpace_fin)

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] in
lemma standardBasis_apply (i : Fin (n + 1)) :
    (standardBasis : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) i =
      Pi.single (Fin.cast finrank_euclideanSpace_fin.symm i) 1 := by
  simp [standardBasis, Module.Basis.reindex_apply, Pi.basisFun_apply]

omit [T2Space M] in
theorem frameSign_vecCons_cutoffField_mfderiv_chart_symm (oW : ContinuousTangentOrientation (n + 1) M)
    {c₀ : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hseg : segment ℝ 0 c₀ ⊆ Ψ.chart.target)
    (w : Fin n → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) :
    frameSign (tangentBasis (Ψ.chart.symm c₀)) (oW (Ψ.chart.symm c₀))
        (Matrix.vecCons (S.cutoffField (Ψ.chart.symm c₀))
          (fun j => mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c₀ (w j))) =
      (Ψ.orientationSign oW : ℤ) * realSign ((standardBasis : Module.Basis (Fin (n + 1)) ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).det (Matrix.vecCons (normalFormField lam c₀) w)) := by
  have hc₀ : c₀ ∈ Ψ.chart.target := hseg (right_mem_segment _ _ _)
  have hy₀ : Ψ.chart.symm c₀ ∈ Ψ.chart.source := Ψ.chart.map_target hc₀
  have hY : S.cutoffField (Ψ.chart.symm c₀) = mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1))
      Ψ.chart.symm c₀ (normalFormField lam c₀) := by
    rw [Ψ.cutoffField_eq_vectorField hy₀]
    have hnf := Ψ.mfderiv_vectorField_eq _ hy₀
    rw [Ψ.chart.right_inv hc₀] at hnf
    have h := Ψ.mdifferentiable.symm_comp_deriv hy₀
    have hv := DFunLike.congr_fun h (S.vectorField (Ψ.chart.symm c₀))
    rw [Ψ.chart.right_inv hc₀] at hv
    change mfderiv _ _ Ψ.chart.symm c₀ (mfderiv _ _ Ψ.chart (Ψ.chart.symm c₀) (S.vectorField (Ψ.chart.symm c₀))) = S.vectorField (Ψ.chart.symm c₀) at hv
    exact hv.symm.trans (congrArg (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1))
      Ψ.chart.symm c₀) hnf)
  rw [hY, vecCons_map]
  obtain ⟨L, hL⟩ : ∃ L : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) ≃ₗ[ℝ] TangentSpace (𝓡 (n + 1)) (Ψ.chart.symm c₀),
      ∀ v, L v = mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c₀ v := by
    let Llin : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →ₗ[ℝ] TangentSpace (𝓡 (n + 1)) (Ψ.chart.symm c₀) :=
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c₀).toLinearMap
    have hinj : Function.Injective Llin := Ψ.mfderiv_chart_symm_injective hc₀
    have hsurj : Function.Surjective Llin := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, finrank_tangentSpace]; exact finrank_euclideanSpace_fin)).1 hinj
    exact ⟨LinearEquiv.ofBijective Llin ⟨hinj, hsurj⟩, fun v => rfl⟩
  have hframe : (fun i => mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c₀
      (Matrix.vecCons (normalFormField lam c₀) w i)) = ⇑L ∘ Matrix.vecCons (normalFormField lam c₀) w := by
    funext i; rw [comp_apply, hL]
  rw [hframe, frameSign_comp_linearEquiv _ _ L standardBasis]
  congr 1
  have hLe : (⇑L ∘ ⇑(standardBasis : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))) =
      Ψ.coordinateFrameAt c₀ := by
    funext i; rw [comp_apply, hL, standardBasis_apply]; rfl
  rw [hLe]
  exact Ψ.frameSign_chartFrameAt_eq_orientationSign oW (convex_segment _ _) hseg (left_mem_segment _ _ _) (right_mem_segment _ _ _)

end AdaptedChart

section

omit S

lemma vecCons_append_eq_comp_finRotate_pow {α : Type*} {lam m N : ℕ} (hN : N = m + lam) (h : lam + (m + 1) = N + 1) (x : α) (A : Fin m → α)
    (B : Fin lam → α) :
    (Matrix.vecCons x (Fin.append A B ∘ Fin.cast hN) ∘ Fin.cast h : Fin (lam + (m + 1)) → α) =
      Fin.append B (Matrix.vecCons x A) ∘ ⇑((finRotate (lam + (m + 1))) ^ lam) := by
  funext i
  simp only [comp_apply]
  set r : Fin (lam + (m + 1)) := ((finRotate (lam + (m + 1))) ^ lam) i with hr
  have hrv : (r : ℕ) = (i + lam) % (lam + (m + 1)) := val_finRotate_pow_apply (N := lam + m) lam i
  have hi := i.isLt
  by_cases hcase : (i : ℕ) ≤ m
  · have hrv' : (r : ℕ) = i + lam := by rw [hrv, Nat.mod_eq_of_lt (by omega)]
    have hr_eq : r = Fin.natAdd lam ⟨i, by omega⟩ := Fin.ext (by rw [hrv']; simp [Nat.add_comm])
    rw [hr_eq, Fin.append_right]
    by_cases h0 : (i : ℕ) = 0
    · have hi0 : (⟨i, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext h0
      have hci : Fin.cast h i = 0 := Fin.ext h0
      rw [hi0, hci, Matrix.cons_val_zero, Matrix.cons_val_zero]
    · have hi1 : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hci : Fin.cast h i = Fin.succ ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi1, hci, Matrix.cons_val_succ, Matrix.cons_val_succ, comp_apply]
      have : Fin.cast hN ⟨(i : ℕ) - 1, by omega⟩ = Fin.castAdd lam ⟨i - 1, by omega⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
  · rw [not_le] at hcase
    have hrv' : (r : ℕ) = i - (m + 1) := by
      rw [hrv]
      have : (i : ℕ) + lam = (i - (m + 1)) + (lam + (m + 1)) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr_eq : r = Fin.castAdd (m + 1) ⟨i - (m + 1), by omega⟩ := Fin.ext (by rw [hrv']; simp)
    rw [hr_eq, Fin.append_left]
    have hci : Fin.cast h i = Fin.succ ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hci, Matrix.cons_val_succ, comp_apply]
    have : Fin.cast hN ⟨(i : ℕ) - 1, by omega⟩ = Fin.natAdd m ⟨i - (m + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.append_right]

end

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] in
lemma mfderiv_apply_congr_basePoint {x x' : M} (h : x = x') (f : M → M) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f x v : EuclideanSpace ℝ (Fin (n + 1))) = mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f x' v := by
  subst h; rfl

namespace CriticalPointBelowLevel

variable {S} {p : M} {b : ℝ} {lam m : ℕ} (Cb : S.CriticalPointBelowLevel p b) (Ψ : S.AdaptedChart p lam)
  (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) {R ε : ℝ} (hR : Ψ.UnstableSphereRadii b R ε)

theorem mfderiv_val_rightSphereAt [RegularValuePreimage.IsRegularValue n S.heightFunction b] (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (v : TangentSpace (𝓡 m) u) {s r₁ : ℝ} (hs : 0 < s) (hsr : s < r₁) (hεr : ε < r₁)
    (hray : ∀ r ∈ Icc (0 : ℝ) r₁, r • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target) :
    (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (Cb.unstableSphere Ψ hk hR u)
        (mfderiv (𝓡 m) (𝓡 n) (Cb.unstableSphere Ψ hk hR) u v) : EuclideanSpace ℝ (Fin (n + 1))) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) (Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1)))))
        (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
          (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))))
          (s • unstableCoordEmbedding lam (m + 1) hk (mfderiv (𝓡 m) (𝓡 (m + 1))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u v))) := by
  set ιU : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
    unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) with hιU
  set c₁ : M := Ψ.unstableChartMap hk ε (u : EuclideanSpace ℝ (Fin (m + 1))) with hc₁
  have hb : S.RegularInteriorLevel b := Cb.regularInteriorLevel
  have hc₁t : AdaptedChart.scaledUnstableEmbedding hk ε (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target :=
    Ψ.scaledUnstableEmbedding_mem_chart_target hk hR.radius_pos hR.radius_lt_chartRadius.le hR.closedBall_subset_target u
  have hc₁src : c₁ ∈ Ψ.chart.source := Ψ.chart.map_target hc₁t
  have hΦc₁ : Ψ.chart c₁ = ε • ιU := by rw [hc₁, GradientSlabData.AdaptedChart.unstableChartMap, Ψ.chart.right_inv hc₁t]; rfl
  have hc₁Sat : c₁ ∈ S.orbitsMeetingLevel b := Cb.unstableChartMap_mem_orbitsMeetingLevel hk hR u
  have hval : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (Cb.unstableSphere Ψ hk hR u) :=
    (RegularValuePreimage.contMDiff_levelSet_inclusion (F := S.heightFunction) (b := b) _).mdifferentiableAt (by simp)
  have hRS : MDifferentiableAt (𝓡 m) (𝓡 n) (Cb.unstableSphere Ψ hk hR) u :=
    (Cb.contMDiff_unstableSphere hk hR u).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (Cb.unstableSphere Ψ hk hR u) (mfderiv (𝓡 m) (𝓡 n) (Cb.unstableSphere Ψ hk hR) u v) =
      mfderiv (𝓡 m) (𝓡 (n + 1)) ((fun x => S.cutoffFlow (S.crossingTime b x) x) ∘ fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
        Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))) u v := by
    have := mfderiv_comp u hval hRS
    rw [show (Subtype.val ∘ Cb.unstableSphere Ψ hk hR) = ((fun x => S.cutoffFlow (S.crossingTime b x) x) ∘
      fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))) from rfl] at this
    rw [this]; rfl
  rw [h1]
  have hsm : MDifferentiableAt (𝓡 m) (𝓡 (n + 1)) (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))) u :=
    ((Ψ.contMDiffAt_unstableChartMap hk hR.radius_pos hR.radius_lt_chartRadius.le hR.closedBall_subset_target u).comp u (contMDiff_coe_sphere (m := ∞) u)).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) c₁ :=
    (hb.contMDiffAt_levelProjection hc₁Sat).mdifferentiableAt (by simp)
  rw [mfderiv_comp u hproj hsm]
  change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) c₁
    (mfderiv (𝓡 m) (𝓡 (n + 1)) (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))) u v) = _
  have h2 : mfderiv (𝓡 m) (𝓡 (n + 1)) (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))) u v =
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
        (AdaptedChart.scaledUnstableEmbedding hk ε (u : EuclideanSpace ℝ (Fin (m + 1))))
        (AdaptedChart.scaledUnstableEmbedding hk ε (mfderiv (𝓡 m) (𝓡 (m + 1))
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u v)) := by
    have hs1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
        (AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε)
        (u : EuclideanSpace ℝ (Fin (m + 1))) (AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε) :=
      (AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε).hasFDerivAt.hasMFDerivAt
    have hs2 : HasMFDerivAt 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
        (AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε u)
        (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
          (AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε u)) :=
      (Ψ.mdifferentiableAt_chart_symm hc₁t).hasMFDerivAt
    have hsm' := (hs2.comp (u : EuclideanSpace ℝ (Fin (m + 1))) hs1)
    have hval' : HasMFDerivAt (𝓡 m) (𝓡 (m + 1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u) :=
      ((contMDiff_coe_sphere (m := ∞) u).mdifferentiableAt (by simp)).hasMFDerivAt
    have := (hsm'.comp u hval').mfderiv
    rw [show (Ψ.chart.symm ∘ ⇑(AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk ε)) ∘ Subtype.val =
      fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => Ψ.unstableChartMap hk ε (w : EuclideanSpace ℝ (Fin (m + 1)))
      from rfl] at this
    rw [this]; rfl
  rw [h2]
  set σ : ℝ := Real.log (s / ε) with hσ
  have hεpos := hR.radius_pos
  have hexp : Real.exp σ * ε = s := by rw [hσ, Real.exp_log (div_pos hs hεpos)]; field_simp
  set t₁ : ℝ := min σ 0 - 1 with ht₁
  set t₂ : ℝ := Real.log (r₁ / ε) with ht₂
  have h0 : (0 : ℝ) ∈ Ioo t₁ t₂ :=
    ⟨by rw [ht₁]; linarith [min_le_right σ 0], by rw [ht₂]; exact Real.log_pos ((one_lt_div hεpos).2 hεr)⟩
  have hσI : σ ∈ Ioo t₁ t₂ := ⟨by rw [ht₁]; linarith [min_le_left σ 0], by
    rw [hσ, ht₂]; exact Real.log_lt_log (div_pos hs hεpos) (div_lt_div_of_pos_right hsr hεpos)⟩
  have hlin : ∀ τ' : ℝ, normalFormFlow lam τ' (Ψ.chart c₁) = (Real.exp τ' * ε) • ιU := fun τ' => by
    rw [hΦc₁, show ε • ιU = unstableCoordEmbedding lam (m + 1) hk (ε • (u : EuclideanSpace ℝ (Fin (m + 1)))) by rw [map_smul],
      linearFlow_unstableCoordEmbedding, map_smul, smul_smul]
  have hin : ∀ τ' ∈ Ioo t₁ t₂, normalFormFlow lam τ' (Ψ.chart c₁) ∈ Ψ.chart.target := by
    intro τ' hτ'
    rw [hlin]
    refine hray _ ⟨by positivity, ?_⟩
    have : Real.exp τ' < r₁ / ε := by
      rw [← Real.exp_log (div_pos (hεpos.trans hεr) hεpos), Real.exp_lt_exp, ← ht₂]; exact hτ'.2
    rw [lt_div_iff₀ hεpos] at this
    exact this.le
  have hθσ : S.cutoffFlow σ c₁ = Ψ.chart.symm (s • ιU) := by rw [Ψ.flow_eq_symm_normalFormFlow hc₁src h0 hin hσI, hlin, hexp]
  have hev : (fun x => S.cutoffFlow (S.crossingTime b x) x) =ᶠ[𝓝 c₁] ((fun x => S.cutoffFlow (S.crossingTime b x) x) ∘ S.cutoffFlow σ) := by
    filter_upwards [hb.isOpen_orbitsMeetingLevel.mem_nhds hc₁Sat] with x hx
    exact (hb.levelProjection_flow hx σ).symm
  rw [hev.mfderiv_eq]
  have hprojσ : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) (S.cutoffFlow σ c₁) :=
    (hb.contMDiffAt_levelProjection (by rw [S.flow_mem_orbitsMeetingLevel_iff]; exact hc₁Sat)).mdifferentiableAt (by simp)
  rw [mfderiv_comp c₁ hprojσ (S.mdifferentiableAt_flow σ c₁)]
  have hdθ := Ψ.mfderiv_flow hc₁src h0 hσI hin
  show mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) (S.cutoffFlow σ c₁) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (S.cutoffFlow σ) c₁ _) = _
  rw [hdθ]
  have hback : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) Ψ.chart c₁
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
        (AdaptedChart.scaledUnstableEmbedding hk ε (u : EuclideanSpace ℝ (Fin (m + 1))))
      (AdaptedChart.scaledUnstableEmbedding hk ε (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v))) =
        AdaptedChart.scaledUnstableEmbedding hk ε (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v) := by
    have h := Ψ.mdifferentiable.comp_symm_deriv hc₁t
    exact DFunLike.congr_fun h _
  change mfderiv _ _ (fun x => S.cutoffFlow (S.crossingTime b x) x) (S.cutoffFlow σ c₁)
    (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm (normalFormFlow lam σ (Ψ.chart c₁))
    (linearFlowCLM lam σ (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) Ψ.chart c₁
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
        (AdaptedChart.scaledUnstableEmbedding hk ε (u : EuclideanSpace ℝ (Fin (m + 1))))
      (AdaptedChart.scaledUnstableEmbedding hk ε (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v)))))) = _
  rw [hback, linearFlowCLM_apply, hlin σ, hexp,
    show AdaptedChart.scaledUnstableEmbedding hk ε (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v) =
      ε • unstableCoordEmbedding lam (m + 1) hk (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v) from rfl,
    show normalFormFlow lam σ (ε • unstableCoordEmbedding lam (m + 1) hk (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v)) =
      s • unstableCoordEmbedding lam (m + 1) hk (mfderiv (𝓡 m) (𝓡 (m + 1)) Subtype.val u v) by
      rw [← map_smul, linearFlow_unstableCoordEmbedding, map_smul, smul_smul, hexp]]
  exact mfderiv_apply_congr_basePoint hθσ _ _

end CriticalPointBelowLevel

namespace CriticalPointBelowLevel

variable {S} {p : M} {b : ℝ} {lam m : ℕ} (Cb : S.CriticalPointBelowLevel p b) (Ψ : S.AdaptedChart p lam)
  (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) {R ε : ℝ} (hR : Ψ.UnstableSphereRadii b R ε)

include hR in
lemma exists_flow_unstableChartMap_eq_symm_smul (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {s r₁ : ℝ} (hs : 0 < s) (hsr : s < r₁)
    (hεr : ε < r₁) (hray : ∀ r ∈ Icc (0 : ℝ) r₁, r • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target) :
    ∃ σ : ℝ, S.cutoffFlow σ (Ψ.unstableChartMap hk ε (u : EuclideanSpace ℝ (Fin (m + 1)))) =
      Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1)))) := by
  set ιU : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
    unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) with hιU
  set c₁ : M := Ψ.unstableChartMap hk ε (u : EuclideanSpace ℝ (Fin (m + 1))) with hc₁
  have hc₁t : AdaptedChart.scaledUnstableEmbedding hk ε (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target :=
    Ψ.scaledUnstableEmbedding_mem_chart_target hk hR.radius_pos hR.radius_lt_chartRadius.le hR.closedBall_subset_target u
  have hc₁src : c₁ ∈ Ψ.chart.source := Ψ.chart.map_target hc₁t
  have hΦc₁ : Ψ.chart c₁ = ε • ιU := by rw [hc₁, GradientSlabData.AdaptedChart.unstableChartMap, Ψ.chart.right_inv hc₁t]; rfl
  set σ : ℝ := Real.log (s / ε) with hσ
  have hεpos := hR.radius_pos
  have hexp : Real.exp σ * ε = s := by rw [hσ, Real.exp_log (div_pos hs hεpos)]; field_simp
  set t₁ : ℝ := min σ 0 - 1 with ht₁
  set t₂ : ℝ := Real.log (r₁ / ε) with ht₂
  have h0 : (0 : ℝ) ∈ Ioo t₁ t₂ :=
    ⟨by rw [ht₁]; linarith [min_le_right σ 0], by rw [ht₂]; exact Real.log_pos ((one_lt_div hεpos).2 hεr)⟩
  have hσI : σ ∈ Ioo t₁ t₂ := ⟨by rw [ht₁]; linarith [min_le_left σ 0], by
    rw [hσ, ht₂]; exact Real.log_lt_log (div_pos hs hεpos) (div_lt_div_of_pos_right hsr hεpos)⟩
  have hlin : ∀ τ' : ℝ, normalFormFlow lam τ' (Ψ.chart c₁) = (Real.exp τ' * ε) • ιU := fun τ' => by
    rw [hΦc₁, show ε • ιU = unstableCoordEmbedding lam (m + 1) hk (ε • (u : EuclideanSpace ℝ (Fin (m + 1)))) by rw [map_smul],
      linearFlow_unstableCoordEmbedding, map_smul, smul_smul]
  have hin : ∀ τ' ∈ Ioo t₁ t₂, normalFormFlow lam τ' (Ψ.chart c₁) ∈ Ψ.chart.target := by
    intro τ' hτ'
    rw [hlin]
    refine hray _ ⟨by positivity, ?_⟩
    have : Real.exp τ' < r₁ / ε := by
      rw [← Real.exp_log (div_pos (hεpos.trans hεr) hεpos), Real.exp_lt_exp, ← ht₂]; exact hτ'.2
    rw [lt_div_iff₀ hεpos] at this
    exact this.le
  exact ⟨σ, by rw [Ψ.flow_eq_symm_normalFormFlow hc₁src h0 hin hσI, hlin, hexp]⟩

lemma mem_orbitsMeetingLevel_and_flow_crossingTime_eq_unstableSphere [RegularValuePreimage.IsRegularValue n S.heightFunction b] (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {s r₁ : ℝ} (hs : 0 < s)
    (hsr : s < r₁) (hεr : ε < r₁)
    (hray : ∀ r ∈ Icc (0 : ℝ) r₁, r • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target) :
    Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1)))) ∈ S.orbitsMeetingLevel b ∧
      S.cutoffFlow (S.crossingTime b (Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))))))
        (Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))))) = (Cb.unstableSphere Ψ hk hR u : M) := by
  obtain ⟨σ, hσ⟩ := exists_flow_unstableChartMap_eq_symm_smul (Ψ := Ψ) (hk := hk) (hR := hR) u hs hsr hεr hray
  have hSat : S.cutoffFlow σ (Ψ.unstableChartMap hk ε (u : EuclideanSpace ℝ (Fin (m + 1)))) ∈ S.orbitsMeetingLevel b := by
    rw [S.flow_mem_orbitsMeetingLevel_iff]; exact Cb.unstableChartMap_mem_orbitsMeetingLevel hk hR u
  refine ⟨hσ ▸ hSat, ?_⟩
  rw [← hσ]
  exact Cb.regularInteriorLevel.levelProjection_flow (Cb.unstableChartMap_mem_orbitsMeetingLevel hk hR u) σ

omit [T2Space M] in
lemma frameSign_congr_point (oW : ContinuousTangentOrientation (n + 1) M) {x x' : M} (h : x = x')
    (f : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    frameSign (tangentBasis x) (oW x) f = frameSign (tangentBasis x') (oW x') f := by
  subst h; rfl

omit S in
lemma realSign_neg_one_pow_mul (k : ℕ) (x : ℝ) : realSign ((-1 : ℝ) ^ k * x) = (-1 : ℤ) ^ k * realSign x := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, hk.neg_one_pow, one_mul, one_mul]
  · rw [hk.neg_one_pow, hk.neg_one_pow, neg_one_mul, neg_one_mul]
    unfold realSign
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [if_neg (not_lt.2 hx.le), if_pos hx, if_pos (neg_pos.2 hx)]; norm_num
    · subst hx; simp
    · rw [if_pos hx, if_neg (not_lt.2 (neg_nonpos.2 hx.le)), if_pos (neg_neg_of_pos hx)]

theorem frameSign_unstableSphere_append_stable [RegularValuePreimage.IsRegularValue n S.heightFunction b] (hbwin : b ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (oW : ContinuousTangentOrientation (n + 1) M) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {s r₁ : ℝ} (hs : 0 < s) (hsr : s < r₁)
    (hεr : ε < r₁) (hray : ∀ r ∈ Icc (0 : ℝ) r₁, r • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ψ.chart.target)
    (hmn : m + lam = n) (Cf : Fin lam → TangentSpace (𝓡 n) (Cb.unstableSphere Ψ hk hR u))
    (hCf : ∀ j, (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (Cb.unstableSphere Ψ hk hR u) (Cf j) :
        EuclideanSpace ℝ (Fin (n + 1))) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x)
        (Ψ.chart.symm (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1)))))
        (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm
          (s • unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))))
          (stableCoordEmbedding lam (m + 1) hk (EuclideanSpace.basisFun (Fin lam) ℝ j)))) :
    frameSign (tangentBasis (Cb.unstableSphere Ψ hk hR u)) (S.gradientLevelOrientation oW b (Cb.unstableSphere Ψ hk hR u))
        (Fin.append (fun i => mfderiv (𝓡 m) (𝓡 n) (Cb.unstableSphere Ψ hk hR) u (tangentBasis u i)) Cf ∘ Fin.cast hmn.symm) =
      (-1 : ℤ) ^ (lam * (m + 1)) * (Ψ.orientationSign oW : ℤ) * basisSign (tangentBasis u) (standardSphereOrientation m u) := by
  set ιU : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
    unstableCoordEmbedding lam (m + 1) hk (u : EuclideanSpace ℝ (Fin (m + 1))) with hιU
  set c₀ : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) := s • ιU with hc₀
  set ιv : Fin m → EuclideanSpace ℝ (Fin (m + 1)) := fun i =>
    mfderiv (𝓡 m) (𝓡 (m + 1)) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _) u (tangentBasis u i) with hιv
  set w : Fin n → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
    Fin.append (fun i => s • unstableCoordEmbedding lam (m + 1) hk (ιv i))
    (fun j => stableCoordEmbedding lam (m + 1) hk (EuclideanSpace.basisFun (Fin lam) ℝ j)) ∘ Fin.cast hmn.symm with hw
  set a : Fin n → TangentSpace (𝓡 (n + 1)) (Ψ.chart.symm c₀) := fun j =>
    mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Ψ.chart.symm c₀ (w j) with ha
  obtain ⟨hy₀Sat, hproj⟩ := Cb.mem_orbitsMeetingLevel_and_flow_crossingTime_eq_unstableSphere Ψ hk hR u hs hsr hεr hray
  have hseg : segment ℝ 0 c₀ ⊆ Ψ.chart.target := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    show (0 : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) + t • (c₀ - 0) ∈ Ψ.chart.target
    rw [zero_add, sub_zero, hc₀, smul_smul]
    exact hray _ ⟨mul_nonneg ht.1 hs.le, by nlinarith [ht.2, hs, ht.1]⟩
  have hκ : lam + (m + 1) = n + 1 := by omega
  have hBU := basisSign_stdSphereOrientation_eq_realSign_det u
  have hmodel : (AdaptedChart.standardBasis : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).det
      (Matrix.vecCons (normalFormField lam c₀) w) =
      ((-1 : ℝ) ^ (lam + m)) ^ lam * (s * s ^ m * (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det
        (Matrix.vecCons (u : EuclideanSpace ℝ (Fin (m + 1))) ιv)) := by
    have hstd : normalFormField lam c₀ = c₀ := by
      rw [hc₀, hιU, ← map_smul, normalFormField_unstableCoordEmbedding]
    have hE : (AdaptedChart.standardBasis : Module.Basis (Fin (n + 1)) ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) =
        (indexCoindexBasis lam (m + 1) hk).reindex (finCongr hκ) := by
      refine Module.Basis.eq_of_apply_eq fun i => ?_
      rw [AdaptedChart.standardBasis_apply, Module.Basis.reindex_apply, indexCoindexBasis_apply]
      rfl
    rw [hstd, hE, Module.Basis.det_reindex, show ⇑(finCongr hκ) = Fin.cast hκ from rfl, hw,
      vecCons_append_eq_comp_finRotate_pow hmn.symm hκ]
    erw [det_comp_finRotate_pow (N := lam + m) (indexCoindexBasis lam (m + 1) hk) _ lam]
    have hblock : Matrix.vecCons c₀ (fun i => s • unstableCoordEmbedding lam (m + 1) hk (ιv i)) =
        fun i => unstableCoordEmbedding lam (m + 1) hk
          (Matrix.vecCons (s • (u : EuclideanSpace ℝ (Fin (m + 1)))) (fun i => s • ιv i) i) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [hc₀, hιU, map_smul]
      · simp [map_smul]
    rw [hblock]
    erw [det_indexCoindexBasis_append lam (m + 1) hk (Matrix.vecCons (s • (u : EuclideanSpace ℝ (Fin (m + 1)))) (fun i => s • ιv i)),
      det_vecCons_smul]
  have hD : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det (Matrix.vecCons (u : EuclideanSpace ℝ (Fin (m + 1))) ιv) ≠ 0 := by
    intro h0
    rw [h0, realSign_zero] at hBU
    rcases basisSign_eq_one_or_neg_one (tangentBasis u) (standardSphereOrientation m u) with h1 | h1 <;> rw [h1] at hBU <;> norm_num at hBU
  have hmodel_ne : (AdaptedChart.standardBasis : Module.Basis (Fin (n + 1)) ℝ
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).det (Matrix.vecCons (normalFormField lam c₀) w) ≠ 0 := by
    rw [hmodel]
    refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num))) (mul_ne_zero (mul_ne_zero hs.ne' (pow_ne_zero _ hs.ne')) hD)
  have hY := Ψ.frameSign_vecCons_cutoffField_mfderiv_chart_symm oW hseg w
  have hdet : (tangentBasis (Ψ.chart.symm c₀)).det (Matrix.vecCons (S.cutoffField (Ψ.chart.symm c₀)) a) ≠ 0 := by
    intro h0
    have : frameSign (tangentBasis (Ψ.chart.symm c₀)) (oW (Ψ.chart.symm c₀)) (Matrix.vecCons (S.cutoffField (Ψ.chart.symm c₀)) a) = 0 := by
      unfold frameSign; rw [h0, realSign_zero, mul_zero]
    rw [this] at hY
    have hcs : ((Ψ.orientationSign oW : ℤ)) ≠ 0 := Units.ne_zero _
    have hrs : realSign ((AdaptedChart.standardBasis : Module.Basis (Fin (n + 1)) ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).det (Matrix.vecCons (normalFormField lam c₀) w)) ≠ 0 := by
      rcases realSign_eq_one_or_neg_one_of_ne_zero hmodel_ne with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero hcs hrs hY.symm
  rw [GradientSlabData.gradientLevelOrientation, frameSign_levelOrientation]
  have hcols : transverseFrame (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (fun z : ↥(S.heightFunction ⁻¹' {b}) => S.vectorField z) (Cb.unstableSphere Ψ hk hR u)
      (Fin.append (fun i => mfderiv (𝓡 m) (𝓡 n) (Cb.unstableSphere Ψ hk hR) u (tangentBasis u i)) Cf ∘ Fin.cast hmn.symm) =
      Matrix.vecCons (S.vectorField (Cb.unstableSphere Ψ hk hR u : M))
        (fun j => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime b x) x) (Ψ.chart.symm c₀) (a j)) := by
    unfold transverseFrame
    congr 1
    funext j
    simp only [comp_apply, ha, hw]
    generalize Fin.cast hmn.symm j = x
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) x
    · rw [Fin.append_left, Fin.append_left]
      exact Cb.mfderiv_val_rightSphereAt Ψ hk hR u (tangentBasis u i) hs hsr hεr hray
    · rw [Fin.append_right, Fin.append_right]
      exact hCf j'
  rw [hcols]
  refine (frameSign_congr_point oW hproj.symm _).trans ?_
  rw [show S.vectorField (Cb.unstableSphere Ψ hk hR u : M) = S.vectorField (S.cutoffFlow (S.crossingTime b (Ψ.chart.symm c₀)) (Ψ.chart.symm c₀)) from by rw [hproj],
    S.frameSign_mfderiv_levelProjection Cb.regularInteriorLevel hbwin oW hy₀Sat a hdet, hY, hmodel, ← pow_mul, realSign_neg_one_pow_mul, realSign_mul,
    realSign_of_pos (by positivity), one_mul, ← hBU]
  have hpar : ((-1 : ℤ) ^ ((lam + m) * lam)) = (-1) ^ (lam * (m + 1)) := by
    have h2 : Even ((lam + m) * lam + lam * (m + 1)) := by
      have : (lam + m) * lam + lam * (m + 1) = 2 * (lam * m) + lam * (lam + 1) := by ring
      rw [this]; exact (even_two_mul _).add (Nat.even_mul_succ_self lam)
    have h3 : ((-1 : ℤ) ^ ((lam + m) * lam)) * (-1) ^ (lam * (m + 1)) = 1 := by rw [← pow_add, h2.neg_one_pow]
    rcases Nat.even_or_odd (lam * (m + 1)) with he | ho
    · rw [he.neg_one_pow] at h3 ⊢; simpa using h3
    · rw [ho.neg_one_pow] at h3 ⊢; linarith
  rw [hpar]; ring

end CriticalPointBelowLevel

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleDecompositionData

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}
  {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)} (D : HandleDecompositionData T ξ oW)

lemma smul_unstableCoordEmbedding_mem_chart_target {k : ℕ} (hkn : k ≤ n) (p : T.CriticalPointOfIndex k) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.rightSphereDim k + 1))) 1) :
    ∀ r ∈ Icc (0 : ℝ) (D.chartRadius p), r • unstableCoordEmbedding k (D.rightSphereDim k + 1) (D.index_add_rightSphereDim_succ_eq_finrank k hkn) (u : EuclideanSpace ℝ (Fin (D.rightSphereDim k + 1))) ∈
      (D.adaptedChart p).chart.target := by
  intro r hr
  rcases hr.1.eq_or_lt with h0 | hpos
  · rw [← h0, zero_smul, ← (D.adaptedChart p).apply_eq_zero]; exact (D.adaptedChart p).chart.map_source (D.adaptedChart p).mem_source
  · exact (D.adaptedChart p).scaledUnstableEmbedding_mem_chart_target (D.index_add_rightSphereDim_succ_eq_finrank k hkn) hpos hr.2 (D.unstableSphereRadii_succ p).closedBall_subset_target u

theorem mapOrientationSign_unstableSphere_index_zero [Nonempty (T.CriticalPointOfIndex 0)] (p : T.CriticalPointOfIndex 0)
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((D.indexWindowData 0 (Nat.zero_le n)).unstableSphereDim + 1))) 1) :
    IndexZeroBoundaryCoefficient.mapOrientationSign ((D.indexWindowData 0 (Nat.zero_le n)).unstableSphereOrientation p) (D.indexWindowData 0 (Nat.zero_le n)).levelOrientation ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p)
      (D.indexWindowData 0 (Nat.zero_le n)).unstableSphereDim_add_index_eq c = (1 : ℤˣ) * ((D.adaptedChart p).orientationSign oW : ℤ) := by
  have := D.isRegularValue_regularLevel_succ (Nat.zero_le n)
  have key := GradientSlabData.CriticalPointBelowLevel.frameSign_unstableSphere_append_stable (D.criticalPointBelowLevel_succ p) (D.adaptedChart p) (D.index_add_rightSphereDim_succ_eq_finrank 0 (Nat.zero_le n)) (D.unstableSphereRadii_succ p)
    (D.regularLevel_mem_Icc 1 (by omega)) oW c
    (D.unstableSphereRadii_succ p).radius_pos (D.unstableSphereRadii_succ p).radius_lt_chartRadius (D.unstableSphereRadii_succ p).radius_lt_chartRadius (D.smul_unstableCoordEmbedding_mem_chart_target (Nat.zero_le n) p c) (D.rightSphereDim_add_index 0 (Nat.zero_le n))
    (fun j => j.elim0) (fun j => j.elim0)
  rw [zero_mul, pow_zero, one_mul] at key
  unfold IndexZeroBoundaryCoefficient.mapOrientationSign
  rw [Units.val_one, one_mul, mul_assoc]
  have hframe : (fun i : Fin n => mfderiv (𝓡 (D.rightSphereDim 0)) (𝓡 n) ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p) c
      (tangentBasis c (Fin.cast (by have := D.rightSphereDim_add_index 0 (Nat.zero_le n); omega) i))) =
      Fin.append (fun i => mfderiv (𝓡 (D.rightSphereDim 0)) (𝓡 n) ((D.criticalPointBelowLevel_succ p).unstableSphere (D.adaptedChart p) (D.index_add_rightSphereDim_succ_eq_finrank 0 (Nat.zero_le n)) (D.unstableSphereRadii_succ p)) c
        (tangentBasis c i))
        (fun j : Fin 0 => j.elim0) ∘ Fin.cast (D.rightSphereDim_add_index 0 (Nat.zero_le n)).symm := by
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  have h2 : basisSign (tangentBasis ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p c))
      ((D.indexWindowData 0 (Nat.zero_le n)).levelOrientation ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p c)) *
      realSign ((tangentBasis ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p c)).det fun i =>
        mfderiv (𝓡 (D.rightSphereDim 0)) (𝓡 n) ((D.indexWindowData 0 (Nat.zero_le n)).sphereToLevelSet p) c
          (tangentBasis c (Fin.cast (by have := D.rightSphereDim_add_index 0 (Nat.zero_le n); omega) i))) =
      ((D.adaptedChart p).orientationSign oW : ℤ) * basisSign (tangentBasis c) (standardSphereOrientation (D.rightSphereDim 0) c) := by
    rw [← key, hframe]; rfl
  erw [h2]
  show basisSign (tangentBasis c) (standardSphereOrientation (D.rightSphereDim 0) c) * _ = _
  rw [mul_comm ((D.adaptedChart p).orientationSign oW : ℤ), ← mul_assoc,
    ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.IndexWindowData.basisSign_mul_self, one_mul]

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleDecompositionData

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.IndexWindowData

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {l : ℕ}
  (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)

lemma foot_unstableSphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    D.unstableSphereFoot p w (D.sphereToLevelSet p u) =
      (D.unstableAdaptedChart p).chart.symm (Real.sqrt w.width • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1)))) := by
  unfold unstableSphereFoot
  have hσ := D.unstableRayPoint_sqrt_width_mem_unstableSphere p w u
  have h1 : (D.sphereToLevelSet p u).1 = D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel (D.unstableRayPoint p (Real.sqrt w.width) u.1)) (D.unstableRayPoint p (Real.sqrt w.width) u.1) :=
    D.criticalPointBelowLevel_unstableSphere_eq_levelProjection p w u
  rw [h1, (D.regularInteriorLevel_sphereLevel p w).levelProjection_flow (D.unstableSphere_subset_orbitsMeetingLevelOfWidth p w hσ), D.levelProjection_sphereLevel_of_mem_unstableSphere p w hσ]
  rfl

lemma hasFDerivAt_stableCoordEmbedding_at_zero (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) :
    HasFDerivAt (D.levelChartPoint p w z) ((stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))) 0 := by
  have hs : HasFDerivAt (D.levelScale p w) (0 : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (l + 1)) => 1 + ‖x‖ ^ 2 / w.width)
        (0 : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] ℝ) 0 := by
      have h := (((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin (l + 1)))).hasFDerivAt).mul_const (w.width)⁻¹).const_add 1
      have h0 : ((w.width)⁻¹ • (2 • (innerSL ℝ) (0 : EuclideanSpace ℝ (Fin (l + 1))))) =
          (0 : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] ℝ) := by
        ext v; simp
      rw [h0] at h
      rw [show (fun x : EuclideanSpace ℝ (Fin (l + 1)) => 1 + ‖x‖ ^ 2 / w.width) = fun x => 1 + ‖x‖ ^ 2 * (w.width)⁻¹ from
        funext fun x => by rw [div_eq_mul_inv]]
      exact h
    have h2 := h1.sqrt (by simp)
    rw [smul_zero] at h2
    exact h2
  have h := (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank).hasFDerivAt.add (hs.smul_const ((D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z)))
  simpa [levelChartPoint] using h

theorem unstableSphereSign_eq_orientationSign {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
    (hbwin : D.upperLevel ∈ Icc (D.gradientSlabData.lower + 2 * D.gradientSlabData.margin) (D.gradientSlabData.upper - 2 * D.gradientSlabData.margin))
    (hoR : ∀ u, D.unstableSphereOrientation p u = standardSphereOrientation D.unstableSphereDim u) (hoV : D.levelOrientation = D.gradientSlabData.gradientLevelOrientation oW D.upperLevel)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    D.unstableSphereSign p w u = (-1 : ℤ) ^ ((l + 1) * (D.unstableSphereDim + 1)) * ((D.unstableAdaptedChart p).orientationSign oW : ℤ) := by
  unfold unstableSphereSign
  rw [hoR, mul_assoc, D.basisSign_mul_realSign_det_eq_frameSign, hoV]
  set r₁ : ℝ := max (D.unstableChartRadius p) (Real.sqrt (2 * w.width)) with hr₁
  have hwpos := w.width_pos
  have hs : 0 < Real.sqrt w.width := Real.sqrt_pos.2 hwpos
  have hsr : Real.sqrt w.width < r₁ :=
    lt_of_lt_of_le (Real.sqrt_lt_sqrt hwpos.le (by linarith)) (le_max_right _ _)
  have hεr : D.unstableSphereRadius p < r₁ := lt_of_lt_of_le (D.unstableSphereRadii p).radius_lt_chartRadius (le_max_left _ _)
  have hray : ∀ r ∈ Icc (0 : ℝ) r₁, r • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) ∈
      (D.unstableAdaptedChart p).chart.target := by
    intro r hr
    by_cases h : r ≤ D.unstableChartRadius p
    · rcases hr.1.eq_or_lt with h0 | hpos
      · rw [← h0, zero_smul, ← (D.unstableAdaptedChart p).apply_eq_zero]; exact (D.unstableAdaptedChart p).chart.map_source (D.unstableAdaptedChart p).mem_source
      · exact (D.unstableAdaptedChart p).scaledUnstableEmbedding_mem_chart_target D.index_add_succ_eq_finrank hpos h (D.unstableSphereRadii p).closedBall_subset_target u
    · have hr2 : r ≤ Real.sqrt (2 * w.width) := by
        rw [not_le] at h
        rcases max_choice (D.unstableChartRadius p) (Real.sqrt (2 * w.width)) with hm | hm
        · rw [hr₁, hm] at hr; exact absurd hr.2 (not_le.2 h)
        · rw [hr₁, hm] at hr; exact hr.2
      refine w.sumSq_le_subset_target ?_
      show sumSq (r • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1)))) ≤ 2 * w.width
      rw [← map_smul, D.sumSq_unstableCoordEmbedding, norm_smul, mul_pow, norm_eq_of_mem_sphere u, one_pow, mul_one, Real.norm_eq_abs,
        sq_abs]
      calc r ^ 2 ≤ Real.sqrt (2 * w.width) ^ 2 := by gcongr; exact hr.1
        _ = 2 * w.width := Real.sq_sqrt (by linarith)
  have hCf : ∀ j : Fin (l + 1), (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) → ManifoldInterior n C.total) (D.sphereToLevelSet p u)
        (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u) j) : EuclideanSpace ℝ (Fin (n + 1))) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel x) x)
        ((D.unstableAdaptedChart p).chart.symm (Real.sqrt w.width • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1)))))
        (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) (D.unstableAdaptedChart p).chart.symm
          (Real.sqrt w.width • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))))
          (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (EuclideanSpace.basisFun (Fin (l + 1)) ℝ j))) := by
    intro j
    have hz : (D.sphereToLevelSet p u).1 ∈ D.unstableSphereFlowOut p w.width := D.unstableSphere_mem_unstableSphereFlowOut p w u
    have hval : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) → ManifoldInterior n C.total) (D.sphereToLevelSet p u) :=
      (RegularValuePreimage.contMDiff_levelSet_inclusion (F := D.gradientSlabData.heightFunction) (b := D.upperLevel) _).mdifferentiableAt (by simp)
    have hsec : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) (D.upperLevelSection p w (D.sphereToLevelSet p u)) 0 :=
      (D.contMDiffAt_upperLevelSection p w (D.sphereToLevelSet p u) hz).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin (l + 1))) (by rw [D.upperLevelSection_zero p w _ hz]; exact hval) hsec
    rw [D.upperLevelSection_zero p w _ hz] at h1
    have h1' : mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (D.sphereToLevelSet p u) (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u) j) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (n + 1)) (Subtype.val ∘ D.upperLevelSection p w (D.sphereToLevelSet p u)) 0
          (EuclideanSpace.single j 1) := by
      rw [h1]; rfl
    rw [h1']
    have hev : (Subtype.val ∘ D.upperLevelSection p w (D.sphereToLevelSet p u)) =ᶠ[𝓝 0]
        ((fun x => D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel x) x) ∘ (⇑(D.unstableAdaptedChart p).chart.symm ∘ D.levelChartPoint p w (D.sphereToLevelSet p u))) := by
      filter_upwards [(D.isOpen_goodParameterSet p w (D.sphereToLevelSet p u)).mem_nhds (D.zero_mem_goodParameterSet p w (D.sphereToLevelSet p u) hz)] with x hx
      exact D.coe_upperLevelSection_of_mem p w (D.sphereToLevelSet p u) hx
    rw [hev.mfderiv_eq]
    have hc₀t : Real.sqrt w.width • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) ∈ (D.unstableAdaptedChart p).chart.target :=
      hray _ ⟨hs.le, hsr.le⟩
    have hPt0 : D.levelChartPoint p w (D.sphereToLevelSet p u) 0 =
        Real.sqrt w.width • unstableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) := by
      rw [D.levelChartPoint_zero, D.foot_unstableSphere p w u, (D.unstableAdaptedChart p).chart.right_inv hc₀t]
    have h0good := D.zero_mem_goodParameterSet p w (D.sphereToLevelSet p u) hz
    have hPt : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
        (D.levelChartPoint p w (D.sphereToLevelSet p u)) 0 (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank) :=
      (D.hasFDerivAt_stableCoordEmbedding_at_zero p w (D.sphereToLevelSet p u)).hasMFDerivAt
    have hsymm : MDifferentiableAt 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1))
        (D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w (D.sphereToLevelSet p u) 0) := (D.unstableAdaptedChart p).mdifferentiableAt_chart_symm h0good.1
    have hproj : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel x) x)
        ((D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w (D.sphereToLevelSet p u) 0)) :=
      ((D.regularInteriorLevel_upperLevel).contMDiffAt_levelProjection h0good.2).mdifferentiableAt (by simp)
    rw [mfderiv_comp (0 : EuclideanSpace ℝ (Fin (l + 1))) hproj (hsymm.comp 0 hPt.mdifferentiableAt),
      mfderiv_comp (0 : EuclideanSpace ℝ (Fin (l + 1))) hsymm hPt.mdifferentiableAt, hPt.mfderiv]
    change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel x) x) ((D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w (D.sphereToLevelSet p u) 0))
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) (D.unstableAdaptedChart p).chart.symm
        (D.levelChartPoint p w (D.sphereToLevelSet p u) 0) (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (EuclideanSpace.single j 1))) = _
    rw [hPt0, EuclideanSpace.basisFun_apply]
  have key := GradientSlabData.CriticalPointBelowLevel.frameSign_unstableSphere_append_stable (D.criticalPointBelowLevel p) (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) hbwin oW u hs hsr hεr hray D.unstableSphereDim_add_index_eq
    (D.upperLevelSectionFrame p w (D.sphereToLevelSet p u)) hCf
  erw [key]
  rw [mul_comm ((-1 : ℤ) ^ ((l + 1) * (D.unstableSphereDim + 1)) * ((D.unstableAdaptedChart p).orientationSign oW : ℤ)), ← mul_assoc, basisSign_mul_self, one_mul]

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.IndexWindowData

end
