import MonopoleEquations.ThinTubeGluing.PeriodicEquationBallConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicEquationJetBounds

theorem exists_linearIsometryEquiv_deckTransform_eq_add [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (a b : ℤ) :
    ∃ (A : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace) (t : RealFourSpace), ∀ y, L.deckTransform a b y = A y + t := by
  obtain ⟨-, -, h00, hcomp, -, hiso, -⟩ := deckLattice_properties L
  let e : RealFourSpace ≃ RealFourSpace := ⟨L.deckTransform a b, L.deckTransform (-a) (-b),
    fun y => by rw [hcomp, neg_add_cancel, neg_add_cancel, h00],
    fun y => by rw [hcomp, add_neg_cancel, add_neg_cancel, h00]⟩
  let g : RealFourSpace ≃ᵢ RealFourSpace := ⟨e, (hiso a b).2.2⟩
  refine ⟨g.toRealAffineIsometryEquiv.linearIsometryEquiv, g.toRealAffineIsometryEquiv 0, fun y => ?_⟩
  have h := g.toRealAffineIsometryEquiv.map_vadd 0 y
  simp only [vadd_eq_add, add_zero] at h
  rw [← h]; rfl

def prodCongrIsometry (A : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace) (P : MatterSpace ≃ₗᵢ[ℝ] MatterSpace) : (RealFourSpace × MatterSpace) ≃ₗᵢ[ℝ] (RealFourSpace × MatterSpace) :=
  ⟨LinearEquiv.prodCongr A.toLinearEquiv P.toLinearEquiv, fun p => by simp [Prod.norm_def]⟩

@[simp] theorem prodCongrIsometry_apply (A : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace) (P : MatterSpace ≃ₗᵢ[ℝ] MatterSpace) (p : RealFourSpace × MatterSpace) :
    prodCongrIsometry A P p = (A p.1, P p.2) := rfl

theorem norm_iteratedFDeriv_comp_isometry_add {G : RealFourSpace × MatterSpace → EquationSpace} (M : (RealFourSpace × MatterSpace) ≃ₗᵢ[ℝ] (RealFourSpace × MatterSpace)) (t : RealFourSpace × MatterSpace) (j : ℕ)
    (p : RealFourSpace × MatterSpace) : ‖iteratedFDeriv ℝ j (fun q => G (M q + t)) p‖ = ‖iteratedFDeriv ℝ j G (M p + t)‖ := by
  have h := M.norm_iteratedFDeriv_comp_right (fun q => G (q + t)) p j
  rw [iteratedFDeriv_comp_add_right] at h
  exact h

theorem norm_iteratedFDeriv_uncurriedEquation_translation [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (hB : IsTubeBackground L ρ e N) {x : RealFourSpace} (hx : x ∈ tube ρ) (j : ℕ) (v : MatterSpace) :
    ‖iteratedFDeriv ℝ j (uncurriedEquation N) (x, v)‖ = ‖iteratedFDeriv ℝ j (uncurriedEquation N) (L.translation x, v)‖ := by
  obtain ⟨A, t, hA⟩ := exists_linearIsometryEquiv_deckTransform_eq_add L 0 1
  have hTT : IsOpen (tube ρ) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
  have hev : uncurriedEquation N =ᶠ[𝓝 (x, v)] fun q => uncurriedEquation N (prodCongrIsometry A (LinearIsometryEquiv.refl ℝ MatterSpace) q + (t, 0)) := by
    filter_upwards [(hTT.prod isOpen_univ).mem_nhds ⟨hx, mem_univ v⟩] with q hq
    have h1 : A q.1 + t = L.translation q.1 := (hA q.1).symm
    simp only [uncurriedEquation, prodCongrIsometry_apply, LinearIsometryEquiv.coe_refl, id, Prod.mk_add_mk, add_zero, h1]
    exact hB.eq_comp_translation q.1 hq.1 q.2
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_comp_isometry_add]
  have h1 : A x + t = L.translation x := (hA x).symm
  simp only [prodCongrIsometry_apply, LinearIsometryEquiv.coe_refl, id, Prod.mk_add_mk, add_zero, h1]

theorem norm_positiveAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.positiveAction k w‖ = ‖w‖ := by
  have H := (Fact.out : FrameChangeActionProperties)
  have h1 := (H.1 k k hk hk).2.2.2.1 (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w))
  have e1 : (fieldSymmetryAction k (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w))).fst = 0 := by
    show (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)) (0 : CotangentTensor GaugeAlgebra) = 0
    exact map_zero _
  have e2 : (fieldSymmetryAction k (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w))).snd = bifundamentalDoubletFirstRep.positiveAction k w := rfl
  have s1 := WithLp.prod_norm_sq_eq_of_L2 (fieldSymmetryAction k (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w)))
  have s2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w))
  rw [e1, e2, norm_zero, h1] at s1
  have s3 : ‖(WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w)).fst‖ = 0 := by simp
  have s4 : (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w)).snd = w := rfl
  rw [s3, s4] at s2
  have : ‖bifundamentalDoubletFirstRep.positiveAction k w‖ ^ 2 = ‖w‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem positiveAction_positiveAction_of_mem_unitary [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' w) = bifundamentalDoubletFirstRep.positiveAction (k * k') w := by
  have h := congrArg (fun v : FieldSpace => v.snd) (((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w)))
  exact h.symm

theorem positiveAction_one [Fact FrameChangeActionProperties] (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction 1 w = w :=
  congrArg (fun v : FieldSpace => v.snd) ((Fact.out : FrameChangeActionProperties).2.1 (WithLp.toLp 2 ((0 : CotangentTensor GaugeAlgebra), w)))

def thirdTurnRotationLift : SpinGaugeMonoid 2 2 := rotationLift thirdTurnAngle 1

theorem thirdTurnRotationLift_mem_unitary [Fact FrameChangeActionProperties] : thirdTurnRotationLift ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 thirdTurnAngle 1 (one_mem _)

def rotationLiftSpinorIsometry [Fact FrameChangeActionProperties] : MatterSpace ≃ₗᵢ[ℝ] MatterSpace :=
  LinearIsometryEquiv.ofSurjective ⟨(bifundamentalDoubletFirstRep.positiveAction thirdTurnRotationLift).toLinearMap, norm_positiveAction_of_mem_unitary thirdTurnRotationLift_mem_unitary⟩ (fun w =>
    ⟨bifundamentalDoubletFirstRep.positiveAction (star thirdTurnRotationLift) w, by
      show bifundamentalDoubletFirstRep.positiveAction thirdTurnRotationLift (bifundamentalDoubletFirstRep.positiveAction (star thirdTurnRotationLift) w) = w
      rw [positiveAction_positiveAction_of_mem_unitary thirdTurnRotationLift_mem_unitary (Unitary.star_mem thirdTurnRotationLift_mem_unitary), Unitary.mul_star_self_of_mem thirdTurnRotationLift_mem_unitary, positiveAction_one]⟩)

theorem rotationLiftSpinorIsometry_apply [Fact FrameChangeActionProperties] (w : MatterSpace) : rotationLiftSpinorIsometry w = bifundamentalDoubletFirstRep.positiveAction thirdTurnRotationLift w := rfl

def rotationLiftEquationIsometry [Fact FrameChangeActionProperties] : EquationSpace →ₗᵢ[ℝ] EquationSpace :=
  ⟨(equationSymmetryAction thirdTurnRotationLift).toLinearMap, ((Fact.out : FrameChangeActionProperties).1 thirdTurnRotationLift thirdTurnRotationLift thirdTurnRotationLift_mem_unitary thirdTurnRotationLift_mem_unitary).2.2.2.2.1⟩

theorem rotationLiftEquationIsometry_apply [Fact FrameChangeActionProperties] (y : EquationSpace) : rotationLiftEquationIsometry y = equationSymmetryAction thirdTurnRotationLift y := rfl

theorem norm_iteratedFDeriv_uncurriedEquation_screwMotion [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (hB : IsTubeBackground L ρ e N) {x : RealFourSpace} (hx : x ∈ tube ρ) (j : ℕ) (v : MatterSpace) :
    ‖iteratedFDeriv ℝ j (uncurriedEquation N) (x, rotationLiftSpinorIsometry v)‖ = ‖iteratedFDeriv ℝ j (uncurriedEquation N) (L.screwMotion x, v)‖ := by
  obtain ⟨A, t, hA⟩ := exists_linearIsometryEquiv_deckTransform_eq_add L 1 0
  have hTT : IsOpen (tube ρ) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
  have hsR := (deckLattice_properties L).2.2.2.2.1
  have hzx : L.screwMotion x ∈ tube ρ := by
    show threeHalvesRadius (L.deckTransform 1 0 x) < ρ; rw [(hsR 1 0 x).1]; exact hx
  set M := prodCongrIsometry A (LinearIsometryEquiv.refl ℝ MatterSpace) with hM
  set M' := prodCongrIsometry (LinearIsometryEquiv.refl ℝ RealFourSpace) rotationLiftSpinorIsometry with hM'
  have hev : (fun q => uncurriedEquation N (M' q + 0)) =ᶠ[𝓝 (x, v)] fun q => rotationLiftEquationIsometry (uncurriedEquation N (M q + (t, 0))) := by
    filter_upwards [(hTT.prod isOpen_univ).mem_nhds ⟨hx, mem_univ v⟩] with q hq
    have h1 : A q.1 + t = L.screwMotion q.1 := (hA q.1).symm
    simp only [hM, hM', uncurriedEquation, prodCongrIsometry_apply, LinearIsometryEquiv.coe_refl, id, Prod.mk_add_mk, add_zero, h1,
      rotationLiftSpinorIsometry_apply, rotationLiftEquationIsometry_apply]
    exact hB.map_screwLift q.1 hq.1 q.2
  have hsm : ContDiffOn ℝ ∞ (uncurriedEquation N) (tube ρ ×ˢ univ) := hB.contDiffOn_rhs
  have hcd : ContDiffAt ℝ ∞ (fun q => uncurriedEquation N (M q + (t, 0))) (x, v) := by
    have h1 : M (x, v) + (t, 0) = (L.screwMotion x, v) := by
      simp only [hM, prodCongrIsometry_apply, LinearIsometryEquiv.coe_refl, id, Prod.mk_add_mk, add_zero]
      rw [← hA x]; rfl
    have h2 : ContDiffAt ℝ ∞ (uncurriedEquation N) (M (x, v) + (t, 0)) := by
      rw [h1]; exact hsm.contDiffAt ((hTT.prod isOpen_univ).mem_nhds ⟨hzx, mem_univ v⟩)
    exact h2.comp (x, v) (M.contDiff.add contDiff_const).contDiffAt
  have e1 := norm_iteratedFDeriv_comp_isometry_add (G := uncurriedEquation N) M' 0 j (x, v)
  have e2 := norm_iteratedFDeriv_comp_isometry_add (G := uncurriedEquation N) M (t, 0) j (x, v)
  have e3 := rotationLiftEquationIsometry.norm_iteratedFDeriv_comp_left hcd (i := j) (by exact_mod_cast le_top)
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds] at e1
  have e4 : M' (x, v) + 0 = (x, rotationLiftSpinorIsometry v) := by simp [hM']
  have e5 : M (x, v) + (t, 0) = (L.screwMotion x, v) := by
    simp only [hM, prodCongrIsometry_apply, LinearIsometryEquiv.coe_refl, id, Prod.mk_add_mk, add_zero]
    rw [← hA x]; rfl
  rw [e4] at e1; rw [e5] at e2
  rw [← e1, ← e2]; exact e3

def HasSameJetNorms (N : RealFourSpace → MatterSpace → EquationSpace) (y y' : RealFourSpace) : Prop :=
  ∀ j w, ∃ w', ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y, w)‖ = ‖iteratedFDeriv ℝ j (uncurriedEquation N) (y', w')‖

theorem hasSameJetNorms_refl (N : RealFourSpace → MatterSpace → EquationSpace) (y : RealFourSpace) : HasSameJetNorms N y y := fun _ w => ⟨w, rfl⟩

theorem hasSameJetNorms_trans {N : RealFourSpace → MatterSpace → EquationSpace} {y y' y'' : RealFourSpace} (h1 : HasSameJetNorms N y y') (h2 : HasSameJetNorms N y' y'') : HasSameJetNorms N y y'' :=
  fun j w => by
    obtain ⟨w1, e1⟩ := h1 j w
    obtain ⟨w2, e2⟩ := h2 j w1
    exact ⟨w2, e1.trans e2⟩

theorem exists_norm_iteratedFDeriv_eq_deckTransform [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (hB : IsTubeBackground L ρ e N) {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) (j : ℕ) (v : MatterSpace) :
    ∃ v', ‖iteratedFDeriv ℝ j (uncurriedEquation N) (x, v)‖ = ‖iteratedFDeriv ℝ j (uncurriedEquation N) (L.deckTransform a b x, v')‖ := by
  obtain ⟨-, -, h00, hcomp, hsR, -⟩ := deckLattice_properties L
  have hmem : ∀ a b y, y ∈ tube ρ → L.deckTransform a b y ∈ tube ρ := fun a b y hy => by
    show threeHalvesRadius _ < ρ; rw [(hsR a b y).1]; exact hy
  have Rm : ∀ y ∈ tube ρ, HasSameJetNorms N y (L.translation y) ∧ HasSameJetNorms N (L.translation y) y := fun y hy =>
    ⟨fun j w => ⟨w, norm_iteratedFDeriv_uncurriedEquation_translation hB hy j w⟩, fun j w => ⟨w, (norm_iteratedFDeriv_uncurriedEquation_translation hB hy j w).symm⟩⟩
  have Rz : ∀ y ∈ tube ρ, HasSameJetNorms N y (L.screwMotion y) ∧ HasSameJetNorms N (L.screwMotion y) y := fun y hy =>
    ⟨fun j w => ⟨rotationLiftSpinorIsometry.symm w, by rw [← norm_iteratedFDeriv_uncurriedEquation_screwMotion hB hy j, LinearIsometryEquiv.apply_symm_apply]⟩,
     fun j w => ⟨rotationLiftSpinorIsometry w, (norm_iteratedFDeriv_uncurriedEquation_screwMotion hB hy j w).symm⟩⟩
  have hb : ∀ b : ℤ, ∀ y ∈ tube ρ, HasSameJetNorms N y (L.deckTransform 0 b y) ∧ HasSameJetNorms N (L.deckTransform 0 b y) y := by
    intro b
    refine Int.induction_on b ?_ ?_ ?_
    · intro y hy; rw [h00]; exact ⟨hasSameJetNorms_refl _ _, hasSameJetNorms_refl _ _⟩
    · intro i ih y hy
      have e : L.deckTransform 0 ((i : ℤ) + 1) y = L.translation (L.deckTransform 0 i y) := by
        show _ = L.deckTransform 0 1 (L.deckTransform 0 i y); rw [hcomp, zero_add]; congr 1; ring
      rw [e]
      obtain ⟨h1, h2⟩ := ih y hy
      obtain ⟨h3, h4⟩ := Rm _ (hmem 0 i y hy)
      exact ⟨hasSameJetNorms_trans h1 h3, hasSameJetNorms_trans h4 h2⟩
    · intro i ih y hy
      have e : L.deckTransform 0 (-(i : ℤ)) y = L.translation (L.deckTransform 0 (-(i : ℤ) - 1) y) := by
        show _ = L.deckTransform 0 1 (L.deckTransform 0 (-(i : ℤ) - 1) y); rw [hcomp, zero_add]; congr 1; ring
      obtain ⟨h1, h2⟩ := ih y hy
      obtain ⟨h3, h4⟩ := Rm _ (hmem 0 (-(i : ℤ) - 1) y hy)
      rw [e] at h1 h2
      exact ⟨hasSameJetNorms_trans h1 h4, hasSameJetNorms_trans h3 h2⟩
  have ha : ∀ a : ℤ, ∀ y ∈ tube ρ, HasSameJetNorms N y (L.deckTransform a 0 y) ∧ HasSameJetNorms N (L.deckTransform a 0 y) y := by
    intro a
    refine Int.induction_on a ?_ ?_ ?_
    · intro y hy; rw [h00]; exact ⟨hasSameJetNorms_refl _ _, hasSameJetNorms_refl _ _⟩
    · intro i ih y hy
      have e : L.deckTransform ((i : ℤ) + 1) 0 y = L.screwMotion (L.deckTransform i 0 y) := by
        show _ = L.deckTransform 1 0 (L.deckTransform i 0 y); rw [hcomp, zero_add]; congr 1; ring
      rw [e]
      obtain ⟨h1, h2⟩ := ih y hy
      obtain ⟨h3, h4⟩ := Rz _ (hmem i 0 y hy)
      exact ⟨hasSameJetNorms_trans h1 h3, hasSameJetNorms_trans h4 h2⟩
    · intro i ih y hy
      have e : L.deckTransform (-(i : ℤ)) 0 y = L.screwMotion (L.deckTransform (-(i : ℤ) - 1) 0 y) := by
        show _ = L.deckTransform 1 0 (L.deckTransform (-(i : ℤ) - 1) 0 y); rw [hcomp, zero_add]; congr 1; ring
      obtain ⟨h1, h2⟩ := ih y hy
      obtain ⟨h3, h4⟩ := Rz _ (hmem (-(i : ℤ) - 1) 0 y hy)
      rw [e] at h1 h2
      exact ⟨hasSameJetNorms_trans h1 h4, hasSameJetNorms_trans h3 h2⟩
  have e : L.deckTransform a b x = L.deckTransform a 0 (L.deckTransform 0 b x) := by rw [hcomp, add_zero, zero_add]
  rw [e]
  exact hasSameJetNorms_trans (hb b x hx).1 (ha a _ (hmem 0 b x hx)).1 j v

theorem exists_eventually_norm_iteratedFDeriv_le [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] {ι : Type} {l : Filter ι} {F : TubeFieldFamily ι}
    {N₀ : RealFourSpace → MatterSpace → EquationSpace} (hadm : F.IsAdmissible l N₀) (k : ℕ) (J : ℝ) : ∃ C, 1 ≤ C ∧ ∀ᶠ n in l,
    ∀ x ∈ tube J, ∀ v, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (uncurriedEquation (F.nonlinearity n)) (x, v)‖ ≤ C := by
  obtain ⟨R₁, R₂, Nz, h1, hZ, rfl⟩ := hadm.exists_admissiblePerturbation_eq_rhsFromZetaFrame
  obtain ⟨hsm0, -, -, -, -, -, hq7, -⟩ := (Fact.out : RightHandSideProperties).1 R₁ R₂ Nz h1 hZ
  obtain ⟨C₀, -, hC₀⟩ := hq7 k
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ (0, 0) 0 (Nat.zero_le _))
  refine ⟨C₀ + 2, by linarith, ?_⟩
  filter_upwards [hadm.eventually_isTubeBackground_and_solvesOn, hadm.eventually_isCloseToModel k 1 J one_pos, hadm.tendsto_radius.eventually (eventually_gt_atTop J)] with
    n hbg hcl hρ
  intro x hx v j hj
  have hB := hbg.1
  have hxρ : x ∈ tube (F.radius n) := lt_trans hx hρ
  obtain ⟨-, -, -, -, hsR, -, -, hcell, -, hcb⟩ := deckLattice_properties (F.lattice n)
  obtain ⟨⟨a, b⟩, hc, -⟩ := hcell x
  obtain ⟨v', hv'⟩ := exists_norm_iteratedFDeriv_eq_deckTransform hB hxρ a b j v
  rw [hv']
  have hx₀ρ : (F.lattice n).deckTransform a b x ∈ tube (F.radius n) := by
    show threeHalvesRadius _ < _; rw [(hsR a b x).1]; exact hxρ
  have hbox : (F.lattice n).deckTransform a b x ∈ box 4 J := by
    obtain ⟨c1, c3⟩ := hcb _ hc
    have hm := hcl.mesh_le
    refine ⟨by linarith, by linarith, ?_⟩
    rw [(hsR a b x).1]; exact le_of_lt hx
  have hd := hcl.norm_iteratedFDeriv_rhs_sub_le _ hbox v' j hj
  have hTT : IsOpen (tube (F.radius n)) := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 _).1
  have hat : ContDiffAt ℝ ∞ (uncurriedEquation (F.nonlinearity n)) ((F.lattice n).deckTransform a b x, v') :=
    hbg.1.contDiffOn_rhs.contDiffAt ((hTT.prod isOpen_univ).mem_nhds ⟨hx₀ρ, mem_univ _⟩)
  have hq : ContDiff ℝ ∞ (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame Nz p.1 p.2) := hsm0
  have hfun : uncurriedEquation (F.nonlinearity n) = (fun p : RealFourSpace × MatterSpace => F.nonlinearity n p.1 p.2 - rhsFromZetaFrame Nz p.1 p.2) +
      (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame Nz p.1 p.2) := by
    funext p; simp [uncurriedEquation]
  have hg : ContDiffAt ℝ j (fun p : RealFourSpace × MatterSpace => F.nonlinearity n p.1 p.2 - rhsFromZetaFrame Nz p.1 p.2) ((F.lattice n).deckTransform a b x, v') :=
    (hat.sub hq.contDiffAt).of_le (by exact_mod_cast le_top)
  rw [hfun, iteratedFDeriv_add_apply hg (hq.contDiffAt.of_le (by exact_mod_cast le_top))]
  have := hC₀ ((F.lattice n).deckTransform a b x, v') j hj
  exact (norm_add_le _ _).trans (by linarith)

end PeriodicEquationJetBounds
end MonopoleEquations
