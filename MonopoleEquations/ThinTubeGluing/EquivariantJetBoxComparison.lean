import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace DeckInvariantJetNorms

theorem norm_iteratedFDeriv_comp_isometryEquiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : RealFourSpace ≃ᵢ RealFourSpace) (g : RealFourSpace → W) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (g ∘ φ) x‖ = ‖iteratedFDeriv ℝ j g (φ x)‖ := by
  set ψ := φ.toRealAffineIsometryEquiv
  have hψ : ∀ y, φ y = ψ.linearIsometryEquiv y + φ 0 := by
    intro y
    have h := ψ.map_vadd (0 : RealFourSpace) y
    simpa [ψ] using h
  have h1 : g ∘ φ = (fun z => g (z + φ 0)) ∘ ψ.linearIsometryEquiv := by
    funext y
    show g (φ y) = g (ψ.linearIsometryEquiv y + φ 0)
    rw [← hψ y]
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right, ← hψ]

theorem norm_iteratedFDeriv_apply_eq_of_equivariant {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace}
    (hU : IsOpen U) (κ : W →L[ℝ] W) (hκ : ∀ w, ‖κ w‖ = ‖w‖) (φ : RealFourSpace ≃ᵢ RealFourSpace) (hφ : MapsTo φ U U)
    (hφs : ContDiff ℝ ∞ φ) (f : RealFourSpace → W) (hf : ContDiffOn ℝ ∞ f U)
    (heq : ∀ x ∈ U, f x = κ (f (φ x))) (j : ℕ) (x : RealFourSpace) (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j f (φ x)‖ = ‖iteratedFDeriv ℝ j f x‖ := by
  have e1 : f =ᶠ[𝓝 x] κ ∘ (f ∘ φ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => heq y hy)
  have hc : ContDiffOn ℝ ∞ (f ∘ φ) U := hf.comp hφs.contDiffOn hφ
  let κi : W →ₗᵢ[ℝ] W := { toLinearMap := κ.toLinearMap, norm_map' := hκ }
  have hk : (κ ∘ (f ∘ φ) : RealFourSpace → W) = κi ∘ (f ∘ φ) := rfl
  rw [(e1.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen (f := κ ∘ (f ∘ φ)) j hU hx, hk,
    LinearIsometry.norm_iteratedFDerivWithin_comp_left κi (hc x hx) hU.uniqueDiffOn hx
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen (f := f ∘ φ) j hU hx, norm_iteratedFDeriv_comp_isometryEquiv]

theorem exists_isometryEquiv_eq_deckTransform (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (a b : ℤ) : ∃ φ : RealFourSpace ≃ᵢ RealFourSpace, ⇑φ = L.deckTransform a b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
  obtain ⟨-, -, h00, hcomp, -, hsm, -⟩ := hL L
  have hl : Function.LeftInverse (L.deckTransform (-a) (-b)) (L.deckTransform a b) := by
    intro x
    rw [hcomp, neg_add_cancel, neg_add_cancel, h00]
  have hr : Function.RightInverse (L.deckTransform (-a) (-b)) (L.deckTransform a b) := by
    intro x
    rw [hcomp, add_neg_cancel, add_neg_cancel, h00]
  exact ⟨⟨⟨L.deckTransform a b, L.deckTransform (-a) (-b), hl, hr⟩, (hsm a b).2.2⟩, rfl⟩

theorem mapsTo_deckTransform_tube (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ : ℝ) (a b : ℤ) : MapsTo (L.deckTransform a b) (tube ρ) (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
  obtain ⟨-, -, -, -, hinv, -⟩ := hL L
  intro x hx
  show threeHalvesRadius (L.deckTransform a b x) < ρ
  rw [(hinv a b x).1]
  exact hx

theorem isDeckInvariant_norm_iteratedFDeriv (hC : CoverCoordinateDeckProperties) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : DeckLattice) (ρ : ℝ)
    (κ : W →L[ℝ] W) (f : RealFourSpace → W) (hκ : ∀ w, ‖κ w‖ = ‖w‖) (hf : ContDiffOn ℝ ∞ f (tube ρ))
    (heq : ∀ x ∈ tube ρ, f x = κ (f (L.screwMotion x)) ∧ f x = f (L.translation x)) (j : ℕ) :
    IsDeckInvariant L ρ fun x => ‖iteratedFDeriv ℝ j f x‖ := by
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -, -, -, -, hL, -⟩ := hC'
  obtain ⟨-, -, -, -, -, hsm, -⟩ := hL L
  intro x hx
  obtain ⟨φz, hφz⟩ := exists_isometryEquiv_eq_deckTransform hC L 1 0
  obtain ⟨φm, hφm⟩ := exists_isometryEquiv_eq_deckTransform hC L 0 1
  constructor
  · have h := norm_iteratedFDeriv_apply_eq_of_equivariant (hTT ρ).1 κ hκ φz (by rw [hφz]; exact mapsTo_deckTransform_tube hC L ρ 1 0)
      (by rw [hφz]; exact (hsm 1 0).1) f hf
      (fun y hy => by rw [hφz]; exact (heq y hy).1) j x hx
    rw [hφz] at h
    exact h
  · have h := norm_iteratedFDeriv_apply_eq_of_equivariant (hTT ρ).1 (ContinuousLinearMap.id ℝ W) (fun w => rfl) φm
      (by rw [hφm]; exact mapsTo_deckTransform_tube hC L ρ 0 1) (by rw [hφm]; exact (hsm 0 1).1) f hf
      (fun y hy => by rw [hφm]; exact (heq y hy).2) j x hx
    rw [hφm] at h
    exact h

theorem apply_deckTransform_eq_of_isDeckInvariant (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ) (hu : IsDeckInvariant L ρ u) :
    ∀ a b : ℤ, ∀ x ∈ tube ρ, u (L.deckTransform a b x) = u x := by
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC'
  obtain ⟨-, -, h00, hcomp, -⟩ := hL L
  have hz : ∀ y ∈ tube ρ, u (L.deckTransform 1 0 y) = u y := fun y hy => (hu y hy).1
  have hm : ∀ y ∈ tube ρ, u (L.deckTransform 0 1 y) = u y := fun y hy => (hu y hy).2
  have hA : ∀ a : ℤ, ∀ x ∈ tube ρ, u (L.deckTransform a 0 x) = u x := by
    intro a
    induction a using Int.induction_on with
    | zero => intro x _; rw [h00]
    | succ i ih =>
      intro x hx
      have e : L.deckTransform (i + 1) 0 x = L.deckTransform 1 0 (L.deckTransform i 0 x) := by
        rw [hcomp, show (1 : ℤ) + i = i + 1 by ring, show (0 : ℤ) + 0 = 0 by ring]
      rw [e, hz _ (mapsTo_deckTransform_tube hC L ρ i 0 hx), ih x hx]
    | pred i ih =>
      intro x hx
      have e : L.deckTransform 1 0 (L.deckTransform (-(i : ℤ) - 1) 0 x) = L.deckTransform (-(i : ℤ)) 0 x := by
        rw [hcomp, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, show (0 : ℤ) + 0 = 0 by ring]
      rw [← hz _ (mapsTo_deckTransform_tube hC L ρ _ 0 hx), e, ih x hx]
  have hB : ∀ b : ℤ, ∀ x ∈ tube ρ, u (L.deckTransform 0 b x) = u x := by
    intro b
    induction b using Int.induction_on with
    | zero => intro x _; rw [h00]
    | succ i ih =>
      intro x hx
      have e : L.deckTransform 0 (i + 1) x = L.deckTransform 0 1 (L.deckTransform 0 i x) := by
        rw [hcomp, show (1 : ℤ) + i = i + 1 by ring, show (0 : ℤ) + 0 = 0 by ring]
      rw [e, hm _ (mapsTo_deckTransform_tube hC L ρ 0 i hx), ih x hx]
    | pred i ih =>
      intro x hx
      have e : L.deckTransform 0 1 (L.deckTransform 0 (-(i : ℤ) - 1) x) = L.deckTransform 0 (-(i : ℤ)) x := by
        rw [hcomp, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, show (0 : ℤ) + 0 = 0 by ring]
      rw [← hm _ (mapsTo_deckTransform_tube hC L ρ 0 _ hx), e, ih x hx]
  intro a b x hx
  have e : L.deckTransform a b x = L.deckTransform a 0 (L.deckTransform 0 b x) := by
    rw [hcomp, add_zero, zero_add]
  rw [e, hA a _ (mapsTo_deckTransform_tube hC L ρ 0 b hx), hB b x hx]

theorem exists_mem_fundamentalCell_eq_of_isDeckInvariant (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ) (hu : IsDeckInvariant L ρ u) :
    ∀ x ∈ tube ρ, ∃ y ∈ L.fundamentalCell, threeHalvesRadius y = threeHalvesRadius x ∧ u y = u x := by
  have hC' := hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC'
  obtain ⟨-, -, -, -, hinv, -, -, hcell, -⟩ := hL L
  intro x hx
  obtain ⟨p, hp, -⟩ := hcell x
  exact ⟨L.deckTransform p.1 p.2 x, hp, (hinv p.1 p.2 x).1, apply_deckTransform_eq_of_isDeckInvariant hC L ρ u hu p.1 p.2 x hx⟩

theorem jetNormSq_nonneg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end DeckInvariantJetNorms

open DeckInvariantJetNorms in
theorem equivariantJetBoxComparison [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact LocalJetEstimates] : EquivariantJetBoxComparison := by
  have hC : CoverCoordinateDeckProperties := Fact.out
  have hPB : NormalizedIntegralProperties := Fact.out
  have hJ : LocalJetEstimates := Fact.out
  intro W _ _ _ L ρ κ f hκ hf heq k
  have hC' := hC
  obtain ⟨-, hvol, hvolc, -, -, hsR, -, -, -, -, hTT, -, -, -, -, hL, -⟩ := hC'
  obtain ⟨-, -, -, -, hinv, -⟩ := hL L
  have hN : ∀ j, IsDeckInvariant L ρ fun x => ‖iteratedFDeriv ℝ j f x‖ := isDeckInvariant_norm_iteratedFDeriv hC L ρ κ f hκ hf heq
  have hD : IsDeckInvariant L ρ (jetNormSq k f) := by
    intro x hx
    constructor
    · exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ((hN j x hx).1)
    · exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ((hN j x hx).2)
  refine ⟨hD, hN, ?_, exists_mem_fundamentalCell_eq_of_isDeckInvariant hC L ρ⟩
  intro hmesh
  set u : RealFourSpace → ℝ := fun x => jetNormSq k f x / branchedCoverMetric.volumeDensity (planeComplexCoord x) with hu_def
  have hfn : ∀ K, integralJetNormSq K k f = ∫ x in K, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
    intro K
    show ∫ x in K, jetNormSq k f x = _
    congr 1
    funext x
    rw [hu_def, div_mul_cancel₀ _ (hvol x).2.ne']
  have hcj : ContinuousOn (jetNormSq k f) (tube ρ) :=
    ((hJ W W W ∅ (tube ρ) k isCompact_empty (hTT ρ).1 (empty_subset _)).2.2.2.2 f f hf hf).1
  have hcont : ContinuousOn u (tube ρ) :=
    hcj.div hvolc.continuousOn fun x _ => (hvol x).2.ne'
  have hnn : ∀ x ∈ tube ρ, 0 ≤ u x := fun x _ => div_nonneg (jetNormSq_nonneg k f x) (hvol x).2.le
  have hDu : IsDeckInvariant L ρ u := by
    intro x hx
    refine ⟨?_, ?_⟩
    · show jetNormSq k f (L.deckTransform 1 0 x) / branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform 1 0 x)) = jetNormSq k f x / branchedCoverMetric.volumeDensity (planeComplexCoord x)
      rw [(hinv 1 0 x).2]
      exact congrArg (· / branchedCoverMetric.volumeDensity (planeComplexCoord x)) (hD x hx).1
    · show jetNormSq k f (L.deckTransform 0 1 x) / branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform 0 1 x)) = jetNormSq k f x / branchedCoverMetric.volumeDensity (planeComplexCoord x)
      rw [(hinv 0 1 x).2]
      exact congrArg (· / branchedCoverMetric.volumeDensity (planeComplexCoord x)) (hD x hx).2
  have hA : ∀ ρ₁ ρ₂ a, ρ₂ < ρ → 1 ≤ a → a ≤ 4 → integralJetNormSq (annularBox a ρ₁ ρ₂) k f ≤ 100 * integralJetNormSq (annularBox 1 ρ₁ ρ₂) k f := by
    intro ρ₁ ρ₂ a hρ h1 h4
    obtain ⟨-, -, -, -, -, -, hbox, -⟩ := hPB L ρ u hcont hnn ρ₁ ρ₂ hρ
    rw [hfn, hfn]
    have e1 := (hbox hDu hmesh a h1 h4).2
    have e2 := (hbox hDu hmesh 1 le_rfl (by norm_num)).1
    linarith
  have hbx : ∀ a ρ₂, box a ρ₂ = annularBox a 0 ρ₂ := by
    intro a ρ₂
    ext x
    simp only [box, annularBox, Set.mem_ofPred_eq]
    have := (hsR x).2.1
    tauto
  intro ρ₁ ρ₂ a hρ h1 h4
  refine ⟨hA ρ₁ ρ₂ a hρ h1 h4, ?_⟩
  rw [hbx, hbx]
  exact hA 0 ρ₂ a hρ h1 h4

instance instFactEquivariantJetBoxComparison [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact LocalJetEstimates] :
    Fact EquivariantJetBoxComparison := ⟨equivariantJetBoxComparison⟩

end MonopoleEquations
