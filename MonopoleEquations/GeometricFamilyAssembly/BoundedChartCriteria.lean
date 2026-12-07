import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace AssemblyChartBounds

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> rfl

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := rfl

theorem zero_mem_ball_one : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos

theorem isSmoothNear_of_contDiffOn_ball {φ : RealFourSpace → RealFourSpace} (h : ContDiffOn ℝ ∞ φ (ball 0 1)) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) :
    IsSmoothNear φ x :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy => h.contDiffAt (isOpen_ball.mem_nhds hy)

theorem iteratedFDerivBoundedOn_congr_ball {g₁ g₂ : RealFourSpace → ℝ} {k : ℕ} {K : ℝ} (h : EqOn g₁ g₂ (ball 0 1))
    (hb : IteratedFDerivBoundedOn g₂ (ball 0 1) k K) : IteratedFDerivBoundedOn g₁ (ball 0 1) k K := by
  intro x hx j hj
  have he : g₁ =ᶠ[𝓝 x] g₂ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) h
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb x hx j hj

theorem iteratedFDerivBoundedOn_of_eq_const {g : RealFourSpace → ℝ} {k : ℕ} {K c : ℝ} (h : ∀ x ∈ ball (0 : RealFourSpace) 1, g x = c) (hc : |c| ≤ K) :
    IteratedFDerivBoundedOn g (ball 0 1) k K := by
  refine iteratedFDerivBoundedOn_congr_ball (g₂ := fun _ => c) h ?_
  intro x _ j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; simpa using hc
  · rw [iteratedFDeriv_const_of_ne hj.ne' c]; simpa using (abs_nonneg c).trans hc

theorem iteratedFDerivBoundedOn_of_sub_const {h : RealFourSpace → ℝ} {k : ℕ} {K B a : ℝ} (hs : ContDiffOn ℝ ∞ h (ball 0 1))
    (hb : IteratedFDerivBoundedOn (fun x => h x - a) (ball 0 1) k K) (hB : ∀ x ∈ ball (0 : RealFourSpace) 1, |h x| ≤ B) :
    IteratedFDerivBoundedOn h (ball 0 1) k (K + B) := by
  intro x hx j hj
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb x hx 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; have := hB x hx; linarith
  · have hcd : ContDiffAt ℝ j h x :=
      (hs.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have e : iteratedFDeriv ℝ j (fun x => h x - a) x = iteratedFDeriv ℝ j h x := by
      change iteratedFDeriv ℝ j (h - fun _ => a) x = _
      rw [iteratedFDeriv_sub_apply hcd contDiffAt_const, iteratedFDeriv_const_of_ne hj0.ne']
      simp
    rw [← e]; have := hb x hx j hj; linarith

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hK : K ≤ K') :
    FrameBoundedOn e S k K' := fun x hx => ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j hj).trans hK⟩

theorem frameBoundedOn_zero_of_twelve {e : Frame} {S : Set RealFourSpace} {K : ℝ} (h : FrameBoundedOn e S 12 K) : FrameBoundedOn e S 0 K :=
  fun x hx => ⟨(h x hx).1, fun j hj => (h x hx).2 j (by omega)⟩

theorem eventuallyEq_nhds_zero_of_eqOn_ball {g₁ g₂ : RealFourSpace → ℝ} (h : ∀ x ∈ ball (0 : RealFourSpace) 1, g₁ x = g₂ x) : g₁ =ᶠ[𝓝 0] g₂ :=
  Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) h

theorem fderiv_zero_eq_zero_of_const_on_ball {g : RealFourSpace → ℝ} {c : ℝ} (h : ∀ x ∈ ball (0 : RealFourSpace) 1, g x = c) : fderiv ℝ g 0 = 0 := by
  rw [(eventuallyEq_nhds_zero_of_eqOn_ball (g₂ := fun _ => c) h).fderiv_eq]; simp

theorem covariantDeriv_zero_eq_zero_of_const_on_ball (e : Frame) {g : RealFourSpace → ℝ} {c : ℝ} (h : ∀ x ∈ ball (0 : RealFourSpace) 1, g x = c) :
    covariantDeriv e (0 : Connection ℝ) g 0 = 0 := by
  have hd := fderiv_zero_eq_zero_of_const_on_ball h
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd]

theorem image_mem_nhds_of_isLocalDiffeomorphAt {M N : Type} [TopologicalSpace M] [ChartedSpace RealFourSpace M] [TopologicalSpace N]
    [ChartedSpace RealFourSpace N] {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x) {s : Set M}
    (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨Φ, hx, hfe⟩ := hf
  have hc : ContinuousOn Φ.invFun Φ.target := Φ.contMDiffOn_invFun.continuousOn
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  have hO : IsOpen (Φ.target ∩ Φ.invFun ⁻¹' (t ∩ Φ.source)) :=
    hc.isOpen_inter_preimage Φ.open_target (ht.inter Φ.open_source)
  have hfx : f x = Φ.toFun x := hfe hx
  refine Filter.mem_of_superset (hO.mem_nhds ⟨?_, ?_⟩) ?_
  · rw [hfx]; exact Φ.map_source' hx
  · rw [hfx]; simp only [mem_preimage]; rw [Φ.left_inv' hx]; exact ⟨hxt, hx⟩
  · rintro y ⟨hy, hy2, hy3⟩
    refine ⟨Φ.invFun y, hts hy2, ?_⟩
    have : f (Φ.invFun y) = Φ.toFun (Φ.invFun y) := hfe hy3
    rw [this]; exact Φ.right_inv' hy

theorem not_mem_tsupport_of_isLocalDiffeomorphAt {S : Type} [TopologicalSpace S] [ChartedSpace RealFourSpace S] {pm : RealFourSpace → S} {u : RealFourSpace}
    (hπ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ pm u) (g : S → ℝ) {N : Set RealFourSpace} (hN : N ∈ 𝓝 u)
    (h0 : ∀ y ∈ N, g (pm y) = 0) : pm u ∉ tsupport g := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [image_mem_nhds_of_isLocalDiffeomorphAt hπ hN]
  rintro _ ⟨y, hy, rfl⟩; exact h0 y hy

theorem continuous_evenCoordsToComplex : Continuous TubeModelGeometry.evenCoordsToComplex := by
  have : TubeModelGeometry.evenCoordsToComplex = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by funext x; rfl
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj (0 : Fin 4)).continuous).prodMk (EuclideanSpace.proj (2 : Fin 4)).continuous)

end AssemblyChartBounds
end MonopoleEquations
