import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusEnergyDecay
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem jetsBoundedByScale_mono {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {Γ : Connection W} {u : RealFourSpace → W} {w d d' : ℕ} {x : RealFourSpace} {t t' : ℝ} (h : JetsBoundedByScale e Γ u w d x t)
    (hd : d' ≤ d) (ht : 0 ≤ t) (htt : t ≤ t') : JetsBoundedByScale e Γ u w d' x t' := fun I hI =>
  (h I (le_trans hI hd)).trans (pow_le_pow_left₀ ht htt _)

theorem backgroundJetBound_mono (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) {d d' : ℕ} {x : RealFourSpace} {t t' : ℝ}
    (h : D.BackgroundJetBound P τ d x t) (hd : d' ≤ d) (htt : t ≤ t') : D.BackgroundJetBound P τ d' x t' :=
  ⟨h.nonneg.trans htt, fun i j k => jetsBoundedByScale_mono (h.structureCoeff_jetLe i j k) hd h.nonneg htt,
    fun a => jetsBoundedByScale_mono (h.curvatureResidual_jetLe a) (by omega) h.nonneg htt, jetsBoundedByScale_mono h.chiralSecondOrderResidual_jetLe (by omega) h.nonneg htt⟩

theorem backgroundJetBoundOn_mono (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) {d d' : ℕ} {S S' : Set RealFourSpace}
    {κ κ' : ℝ} (h : D.BackgroundJetBoundOn P τ d S κ) (hd : d' ≤ d) (hS : S' ⊆ S) (hκ : κ ≤ κ') :
    D.BackgroundJetBoundOn P τ d' S' κ' := fun y hy =>
  ⟨backgroundJetBound_mono P τ D (h y (hS hy)).1 hd hκ, (h y (hS hy)).2.trans hκ⟩

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e S' k' K := fun x hx =>
  ⟨(h x (hS hx)).1, fun j hj => (h x (hS hx)).2 j (hj.trans hk)⟩

theorem isSmoothOn_mono {e : Frame} {S S' : Set RealFourSpace} (h : e.IsSmoothOn S) (hS' : IsOpen S')
    (hS : S' ⊆ S) : e.IsSmoothOn S' :=
  ⟨hS', h.contDiffOn.mono hS, fun x hx => h.isInvertible x (hS hx)⟩

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem jetNormSq_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (x : RealFourSpace) : 0 ≤ D.jetNormSq P k x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
    (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem energy_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (S : Set RealFourSpace) : 0 ≤ D.energy P S :=
  setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => jetNormSq_nonneg P D 0 x)

theorem energy_mono (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) {S T : Set RealFourSpace} (hST : S ⊆ T)
    (hT : IntegrableOn (D.jetNormSq P 0) T) : D.energy P S ≤ D.energy P T :=
  setIntegral_mono_set hT (ae_of_all _ fun x => jetNormSq_nonneg P D 0 x) hST.eventuallyLE

theorem energy_add_le_of_disjoint (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) {S T W : Set RealFourSpace} (hST : Disjoint S T)
    (hTm : MeasurableSet T) (hW : S ∪ T ⊆ W) (hi : IntegrableOn (D.jetNormSq P 0) W) :
    D.energy P S + D.energy P T ≤ D.energy P W := by
  unfold LocalConfiguration.energy
  rw [← MeasureTheory.setIntegral_union hST hTm (hi.mono_set (subset_union_left.trans hW))
    (hi.mono_set (subset_union_right.trans hW))]
  exact setIntegral_mono_set hi (ae_of_all _ fun x => jetNormSq_nonneg P D 0 x) hW.eventuallyLE

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < dist x p ∧ dist x p < b := by
  simp [annulus, and_comm]

theorem annulus_subset_annulus {p : RealFourSpace} {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    annulus p a' b' ⊆ annulus p a b := fun x hx => by
  rw [mem_annulus] at *; exact ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem annulus_eq_empty_of_le {p : RealFourSpace} {a b : ℝ} (h : b ≤ a) : annulus p a b = ∅ := by
  ext x; simp only [mem_annulus, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro h1; linarith

theorem disjoint_annulus (p : RealFourSpace) (a b c : ℝ) : Disjoint (annulus p a b) (annulus p b c) := by
  rw [Set.disjoint_left]; intro x h1 h2; rw [mem_annulus] at h1 h2; linarith [h1.2, h2.1]

theorem energy_three_annuli_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) {p q u v : ℝ} (hpq : p ≤ q)
    (hqu : q ≤ u) (huv : u ≤ v) (hi : IntegrableOn (D.jetNormSq P 0) (annulus z p v)) :
    D.energy P (annulus z p q) + D.energy P (annulus z q u) + D.energy P (annulus z u v) ≤ D.energy P (annulus z p v) := by
  have h1 : D.energy P (annulus z p q) + D.energy P (annulus z q u) ≤ D.energy P (annulus z p u) :=
    energy_add_le_of_disjoint P D (disjoint_annulus z p q u) (isOpen_annulus z q u).measurableSet
      (union_subset (annulus_subset_annulus le_rfl hqu) (annulus_subset_annulus hpq le_rfl))
      (hi.mono_set (annulus_subset_annulus le_rfl huv))
  have h2 : D.energy P (annulus z p u) + D.energy P (annulus z u v) ≤ D.energy P (annulus z p v) :=
    energy_add_le_of_disjoint P D (disjoint_annulus z p u v) (isOpen_annulus z u v).measurableSet
      (union_subset (annulus_subset_annulus le_rfl huv) (annulus_subset_annulus (hpq.trans hqu) le_rfl)) hi
  linarith

end AnnulusEnergyDecay
end MonopoleEquations
