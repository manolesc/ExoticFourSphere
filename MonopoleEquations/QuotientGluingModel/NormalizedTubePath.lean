import MonopoleEquations.QuotientGluingModel.LevelPathScalingBounds
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient unitInterval
noncomputable section
namespace MonopoleEquations.LevelConnectingPaths
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem neighbor_injective (D : TubeFace) (j j' : Fin 3) (h : neighbor D j = neighbor D j') : j = j' := by
  cases D <;> fin_cases j <;> fin_cases j' <;> simp_all [neighbor]

theorem neighbor_ne (D : TubeFace) (j : Fin 3) : neighbor D j ≠ D := by
  cases D <;> fin_cases j <;> simp [neighbor]

def cellPhase : CircleProdCircle := (Circle.exp π, 1)

theorem cellPhase_fst_coe : ((cellPhase.1 : Circle) : ℂ) = -1 := by
  simp [cellPhase, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem cellPhase_snd_coe : ((cellPhase.2 : Circle) : ℂ) = 1 := by simp [cellPhase]

theorem polarPoint_scaledLogNorm_cellPhase (P : g.CutoffProfileProperties) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    polarPoint (g.heightUnit • (g.scaledLogNorm (a : ℂ), g.scaledLogNorm (b : ℂ))) ((cellPhase.1 : Circle) : ℂ) ((cellPhase.2 : Circle) : ℂ) =
      ((a : ℂ), (b : ℂ)) := by
  have h0 := (heightUnit_pos P).ne'
  rw [cellPhase_fst_coe, cellPhase_snd_coe]
  simp only [polarPoint, Prod.smul_mk, smul_eq_mul, scaledLogNorm_ofReal]
  have e1 : g.heightUnit * (Real.log |a| / g.heightUnit) = Real.log |a| := by field_simp
  have e2 : g.heightUnit * (Real.log |b| / g.heightUnit) = Real.log |b| := by field_simp
  rw [e1, e2, Real.exp_log (abs_pos.2 ha.ne), Real.exp_log (abs_pos.2 hb.ne'), abs_of_neg ha,
    abs_of_pos hb]
  refine Prod.ext ?_ ?_ <;> simp

theorem truncLogRadius_pos_of_mem_normalizedTubeDomain (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) {D D' : TubeFace} (hne : D ≠ D') {x : ComplexTwoSpace}
    (hx : x ∈ g.normalizedTubeDomain D) (hj : ∀ j, neighbor D j = D' → 0 < neighborLogRadius D j (g.scaledLogNorm x.1) (g.neighborOffset D j x.2)) :
    0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D x) := by
  by_cases hu : g.normalizedTubeChart D x ∈ tube g.params D'
  · rw [← S.image_normalizedTubeChart D'] at hu
    obtain ⟨p', hp', hpu⟩ := hu
    rw [← hpu, S.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    obtain ⟨j, hj', hl, -⟩ := N.neighbor_of_normalizedTubeChart_eq D D' hne x hx p' hp' hpu.symm
    rw [hl]; exact lt_min (hj j hj'.symm) one_pos
  · rw [S.truncLogRadius_of_not_mem_tube D' 1 _ hu]; exact one_pos

theorem normalizedTubeChart_mem_cellSliceSet [ClosedFourManifold X] (hg : g.IsAdmissible) (M : QuotientModel g C X) (IM : ClosedPieceMapCompatible) (IMem : TubeCoordMembership)
    (IO : OffFixedPieceCharacterization) (N : g.TubeNeighborProperties) (S : g.NormalizedTubeChartProperties) (P : g.CutoffProfileProperties) (i : Fin 6) (j : Fin 3)
    (hK : (g.sectors i).endPiece = .firstEnd) (hD' : (g.sectors i).adjacentFace = neighbor (g.sectors i).chartFace j)
    (hDv : (g.sectors i).chartFace ≠ .horizontalNeg ∧ (g.sectors i).chartFace ≠ .horizontalDeck) {x : ComplexTwoSpace}
    (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) (h3 : x.2 ≠ 1) (hρ0 : 0 ≤ g.scaledLogNorm x.1) (hρ1 : g.scaledLogNorm x.1 < 50)
    (hn : ∀ j', 0 ≤ neighborLogRadius (g.sectors i).chartFace j' (g.scaledLogNorm x.1) (g.neighborOffset (g.sectors i).chartFace j' x.2))
    (hpos : ∀ j', (neighbor (g.sectors i).chartFace j' = .horizontalNeg ∨ neighbor (g.sectors i).chartFace j' = .horizontalDeck) →
      0 < neighborLogRadius (g.sectors i).chartFace j' (g.scaledLogNorm x.1) (g.neighborOffset (g.sectors i).chartFace j' x.2))
    (he : g.neighborOffset (g.sectors i).chartFace j x.2 < 100)
    (hkm : ‖logCellCoords (g.sectors i).chartFace j (g.scaledLogNorm x.1) (g.neighborOffset (g.sectors i).chartFace j x.2)‖ < 40)
    (hph : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (g.sectors i).chart (g.fromNormalized (g.sectors i).chartFace x) = ((a : ℂ), (b : ℂ))) :
    x ∈ g.normalizedTubeDomain (g.sectors i).chartFace ∧ g.normalizedTubeChart (g.sectors i).chartFace x ∈ M.offFixedPiece ∧
      g.normalizedTubeChart (g.sectors i).chartFace x ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) cellPhase := by
  set D := (g.sectors i).chartFace with hDdef
  have hPP := ((IMem g hg D x h1 h2 h3).1 hρ1).2 ⟨hρ0, hn⟩
  obtain ⟨p', hp', e⟩ := N.exists_normalizedTubeChart_neighbor_eq D j x hPP.1 he
  have hT : g.normalizedTubeChart D x ∈ tube g.params (neighbor D j) := by rw [← S.image_normalizedTubeChart]; exact ⟨p', hp', e⟩
  set κ := (g.sectors i).chart (g.fromNormalized D x) with hκ
  have hIn : g.InSector i (g.normalizedTubeChart D x) κ := ⟨by rw [hD']; exact hT, g.fromNormalized D x, hPP.1.2.2, rfl, rfl⟩
  obtain ⟨j0, hj0, -, hkmκ⟩ := N.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne D j).symm x hPP.1 p' hp' e.symm
  obtain rfl := neighbor_injective D j j0 hj0
  obtain ⟨-, -, hr⟩ := hkmκ i κ hIn
  have hka : g.scaledLogNormRadius κ < 40 := by unfold GluingData.scaledLogNormRadius; rw [hr]; exact hkm
  obtain ⟨hKd, hm⟩ := ((IM g hg C X M).2.2.2 i _ hPP.2 κ hIn hka)
  have hY : g.normalizedTubeChart D x ∈ M.offFixedPiece := by
    refine (IO g hg C X M).1 _ hPP.2 ?_ ?_
    · exact truncLogRadius_pos_of_mem_normalizedTubeDomain N S (Ne.symm (by intro h; exact hDv.1 h.symm)) hPP.1
        (fun j' hj' => hpos j' (Or.inl hj'))
    · exact truncLogRadius_pos_of_mem_normalizedTubeDomain N S (Ne.symm (by intro h; exact hDv.2 h.symm)) hPP.1
        (fun j' hj' => hpos j' (Or.inr hj'))
  refine ⟨hPP.1, hY, (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2), hka, ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hph
  have hk0 : M.endCellChart 0 (cellPhase, (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2)) = M.pieceMap (.firstEnd, true) κ := by
    simp only [QuotientModel.endCellChart]
    have : polarPoint (g.heightUnit • (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2)) ((cellPhase.1 : Circle) : ℂ) ((cellPhase.2 : Circle) : ℂ) = κ := by
      rw [hab]; exact polarPoint_scaledLogNorm_cellPhase P ha hb
    rw [this]; rfl
  rw [hk0, hm, hK]
  cases hf : (g.sectors i).flipsLabel
  · left; rfl
  · right
    have hU : κ ∈ g.pieceDomain (.firstEnd, true) := hKd
    rw [M.involution_pieceMap (.firstEnd, true) κ hU]; rfl

def normalizedTubePath (g : GluingData) (D : TubeFace) (γ : ℝ → ComplexTwoSpace) (hγ : Continuous fun s : I => γ s)
    (hd : ∀ s : I, ContinuousAt (g.normalizedTubeChart D) (γ s)) : C(I, ComplexTwoSpace) :=
  ⟨fun s => g.normalizedTubeChart D (γ s), continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (f := fun s : I => γ s) (hd s) hγ.continuousAt⟩

@[simp] theorem normalizedTubePath_apply (g : GluingData) (D : TubeFace) (γ : ℝ → ComplexTwoSpace) (hγ : Continuous fun s : I => γ s)
    (hd : ∀ s : I, ContinuousAt (g.normalizedTubeChart D) (γ s)) (s : I) : normalizedTubePath g D γ hγ hd s = g.normalizedTubeChart D (γ s) := rfl

theorem continuousAt_normalizedTubeChart (S : g.NormalizedTubeChartProperties) (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    ContinuousAt (g.normalizedTubeChart D) p :=
  IsLocalDiffeomorphAt.contMDiffAt (S.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp) |>.continuousAt

theorem isArgChangePath_zero_of_arg_const (β : C(I, ComplexTwoSpace)) (Y : Set ComplexTwoSpace) (a : ℝ) (hY : ∀ s, β s ∈ Y)
    (ha : ∀ s, arg (β s).1 = a) : IsArgChangePath β Y (β 0) (β 1) 0 := by
  refine ⟨hY, rfl, rfl, ContinuousMap.const _ a, fun s => ?_, by simp⟩
  simp [phase, ha s]

theorem normalizedTubeChart_vertical_fst (x : ComplexTwoSpace) : (g.normalizedTubeChart .vertical x).1 = (g.fromNormalized .vertical x).1 := rfl
theorem normalizedTubeChart_verticalInv_fst (x : ComplexTwoSpace) : (g.normalizedTubeChart .verticalInv x).1 = -((g.fromNormalized .verticalInv x).1)⁻¹ := by
  show (negInversionSymmetry (deckInvolution (verticalTubeChart g.params (g.fromNormalized .verticalInv x)))).1 = _
  simp [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry, verticalTubeChart]

end MonopoleEquations.LevelConnectingPaths
