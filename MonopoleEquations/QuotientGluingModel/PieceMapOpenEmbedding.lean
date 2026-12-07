import MonopoleEquations.QuotientGluingModel.PolarCellMap
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PolarCellCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma heightUnit_pos (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by
  unfold GluingData.heightUnit; have := hP.depth_ge; linarith

def scaledCellPoint (g : GluingData) (y : CircleProdCircle × (ℝ × ℝ)) : ComplexTwoSpace := polarPoint (g.heightUnit • y.2) y.1.1 y.1.2

lemma scaledCellPoint_eq (g : GluingData) (y : CircleProdCircle × (ℝ × ℝ)) : scaledCellPoint g y = polarCellMap (y.1, g.heightUnit • y.2) := rfl

lemma endCellChart_eq (M : QuotientModel g C X) (i : Fin 2) (y : CircleProdCircle × (ℝ × ℝ)) :
    M.endCellChart i y = M.pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, true) (scaledCellPoint g y) := rfl

lemma scaledLogNorm_exp_mul (g : GluingData) (hr : 0 < g.heightUnit) (a : ℝ) (c : Circle) :
    g.scaledLogNorm (((Real.exp (g.heightUnit * a) : ℝ) : ℂ) * (c : ℂ)) = a := by
  unfold GluingData.scaledLogNorm logNorm
  rw [norm_exp_mul_circle, Real.log_exp]
  field_simp

lemma scaledLogNormRadius_scaledCellPoint (g : GluingData) (hr : 0 < g.heightUnit) (y : CircleProdCircle × (ℝ × ℝ)) : g.scaledLogNormRadius (scaledCellPoint g y) = ‖y.2‖ := by
  obtain ⟨⟨a, b⟩, ⟨r1, r2⟩⟩ := y
  unfold GluingData.scaledLogNormRadius scaledCellPoint polarPoint
  simp only [Prod.smul_mk, smul_eq_mul]
  rw [scaledLogNorm_exp_mul g hr, scaledLogNorm_exp_mul g hr]

lemma scaledCellPoint_mem_endDomain (g : GluingData) (hr : 0 < g.heightUnit) {y : CircleProdCircle × (ℝ × ℝ)} (hy : ‖y.2‖ < 40) : scaledCellPoint g y ∈ g.endDomain :=
  ⟨exp_mul_circle_ne_zero _ _, exp_mul_circle_ne_zero _ _, by rw [scaledLogNormRadius_scaledCellPoint g hr]; exact hy⟩

def radialRescaleHomeomorph (g : GluingData) (hr : 0 < g.heightUnit) : CircleProdCircle × (ℝ × ℝ) ≃ₜ CircleProdCircle × (ℝ × ℝ) :=
  (Homeomorph.refl CircleProdCircle).prodCongr (Homeomorph.smulOfNeZero g.heightUnit hr.ne')

lemma radialRescaleHomeomorph_apply (g : GluingData) (hr : 0 < g.heightUnit) (y : CircleProdCircle × (ℝ × ℝ)) : radialRescaleHomeomorph g hr y = (y.1, g.heightUnit • y.2) :=
  rfl

lemma scaledCellPoint_eq_comp (g : GluingData) (hr : 0 < g.heightUnit) : scaledCellPoint g = polarCellMap ∘ radialRescaleHomeomorph g hr := by
  funext y; rfl

lemma continuous_scaledCellPoint (g : GluingData) (hr : 0 < g.heightUnit) : Continuous (scaledCellPoint g) := by
  rw [scaledCellPoint_eq_comp g hr]; exact continuous_polarCellMap.comp (radialRescaleHomeomorph g hr).continuous

lemma injective_scaledCellPoint (g : GluingData) (hr : 0 < g.heightUnit) : Function.Injective (scaledCellPoint g) := by
  rw [scaledCellPoint_eq_comp g hr]; exact polarCellMap_injective.comp (radialRescaleHomeomorph g hr).injective

lemma isOpen_image_scaledCellPoint (g : GluingData) (hr : 0 < g.heightUnit) {O : Set (CircleProdCircle × (ℝ × ℝ))} (hO : IsOpen O) :
    IsOpen (scaledCellPoint g '' O) := by
  rw [scaledCellPoint_eq_comp g hr, Set.image_comp]
  exact isOpen_image_polarCellMap ((radialRescaleHomeomorph g hr).isOpenMap O hO)

lemma isOpen_image_of_isLocalHomeomorphOn {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {s : Set α}
    (hf : IsLocalHomeomorphOn f s) {O : Set α} (hO : IsOpen O) (hOs : O ⊆ s) :
    IsOpen (f '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf.map_nhds_eq (hOs hx)]
  exact Filter.image_mem_map (hO.mem_nhds hx)

lemma injOn_pieceMap_endDomain_of_ne_middle (M : QuotientModel g C X) {K : GluingPiece} (hK : K ≠ .middle) : InjOn (M.pieceMap (K, true)) g.endDomain := by
  intro u hu v hv h
  have hU : ∀ w ∈ g.endDomain, w ∈ g.pieceDomain (K, true) := fun w hw => by rw [pieceDomain_eq_endDomain_of_ne_middle g hK]; exact hw
  have := (M.isQuotientPresentation.eq_iff_rel (K, true) (K, true) u (hU u hu) v (hU v hv)).1 h
  exact congrArg Prod.snd (eq_of_relAfterSectors_of_ne_middle hK hK this)

lemma isOpenEmbedding_pieceMap_scaledCellPoint (hr : 0 < g.heightUnit) (M : QuotientModel g C X) {K : GluingPiece} (hK : K ≠ .middle) :
    Topology.IsOpenEmbedding
      (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) => M.pieceMap (K, true) (scaledCellPoint g p.1)) := by
  have hS : IsOpen ((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) := isOpen_univ.prod isOpen_ball
  have hgS : MapsTo (scaledCellPoint g) ((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) g.endDomain := fun y hy =>
    scaledCellPoint_mem_endDomain g hr (by simpa using hy.2)
  have hd : IsLocalDiffeomorphOn modelComplexTwoSpace (𝓡 4) ∞ (M.pieceMap (K, true)) g.endDomain := fun x =>
    M.isQuotientPresentation.isLocalDiffeomorphAt (K, true) x.1 (by rw [pieceDomain_eq_endDomain_of_ne_middle g hK]; exact x.2)
  have hloc : IsLocalHomeomorphOn (M.pieceMap (K, true)) g.endDomain := hd.isLocalHomeomorphOn
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (hloc.continuousOn.comp (continuous_scaledCellPoint g hr).continuousOn hgS).domRestrict
  · intro p q h
    exact Subtype.ext (injective_scaledCellPoint g hr (injOn_pieceMap_endDomain_of_ne_middle M hK (hgS p.2) (hgS q.2) h))
  · intro W hW
    have h1 : IsOpen (Subtype.val '' W) := hS.isOpenMap_subtype_val W hW
    have e : (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) => M.pieceMap (K, true) (scaledCellPoint g p.1)) '' W =
        M.pieceMap (K, true) '' (scaledCellPoint g '' (Subtype.val '' W)) := by
      simp only [Set.image_image]
    rw [e]
    refine isOpen_image_of_isLocalHomeomorphOn hloc (isOpen_image_scaledCellPoint g hr h1) ?_
    rintro _ ⟨y, ⟨p, _, rfl⟩, rfl⟩
    exact hgS p.2

end MonopoleEquations.PolarCellCoordinates
