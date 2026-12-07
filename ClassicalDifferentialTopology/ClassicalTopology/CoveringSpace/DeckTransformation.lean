import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

open CategoryTheory

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {f : E → X} (hf : IsQuotientCoveringMap f G)
include hf

lemma apply_smul (g : G) (e : E) : f (g • e) = f e :=
  hf.apply_eq_iff_mem_orbit.mpr (MulAction.mem_orbit e g)

lemma liftPath_smul (γ : C(unitInterval, X)) (e : E) (h : γ 0 = f e) (g : G) :
    hf.isCoveringMap.liftPath γ (g • e) (h.trans (hf.apply_smul g e).symm) =
      ⟨fun t => g • hf.isCoveringMap.liftPath γ e h t, by
        have := hf.toContinuousConstSMul
        exact (hf.isCoveringMap.liftPath γ e h).continuous.const_smul g⟩ := by
  symm
  rw [hf.isCoveringMap.eq_liftPath_iff']
  refine ⟨?_, ?_⟩
  · funext t
    simp only [Function.comp_apply, ContinuousMap.coe_mk, hf.apply_smul]
    exact congr_fun (hf.isCoveringMap.liftPath_lifts γ e h) t
  · simp [hf.isCoveringMap.liftPath_zero]

lemma monodromy_smul {x y : X} (γ : Path.Homotopic.Quotient x y) (e : f ⁻¹' {x}) (g : G) :
    (hf.isCoveringMap.monodromy γ ⟨g • (e : E), by
        rw [Set.mem_preimage, hf.apply_smul]; exact e.2⟩ : E) =
      g • (hf.isCoveringMap.monodromy γ e : E) := by
  induction γ using Quotient.inductionOn with | h γ =>
  change hf.isCoveringMap.liftPath γ (g • (e : E)) _ 1 = g • hf.isCoveringMap.liftPath γ e _ 1
  rw [hf.liftPath_smul γ e (γ.source.trans e.2.symm) g]
  rfl

variable (e₀ : E)

def liftEndpoint (γ : FundamentalGroup X (f e₀)) : E :=
  (hf.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E)

lemma apply_liftEndpoint (γ : FundamentalGroup X (f e₀)) : f (hf.liftEndpoint e₀ γ) = f e₀ :=
  (hf.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩).2

lemma exists_unique_smul_eq_liftEndpoint (γ : FundamentalGroup X (f e₀)) :
    ∃! g : G, g • e₀ = hf.liftEndpoint e₀ γ := by
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp (hf.apply_liftEndpoint e₀ γ)
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have := hf.isCancelSMul
  exact IsCancelSMul.right_cancel' g' g e₀ (hg'.trans hg.symm)

def deckTransformation (γ : FundamentalGroup X (f e₀)) : G := (hf.exists_unique_smul_eq_liftEndpoint e₀ γ).choose

lemma deckTransformation_smul (γ : FundamentalGroup X (f e₀)) : hf.deckTransformation e₀ γ • e₀ = hf.liftEndpoint e₀ γ :=
  (hf.exists_unique_smul_eq_liftEndpoint e₀ γ).choose_spec.1

lemma deckTransformation_eq_of_smul_eq {γ : FundamentalGroup X (f e₀)} {g : G} (h : g • e₀ = hf.liftEndpoint e₀ γ) :
    hf.deckTransformation e₀ γ = g :=
  ((hf.exists_unique_smul_eq_liftEndpoint e₀ γ).choose_spec.2 g h).symm

lemma liftEndpoint_mul (γ γ' : FundamentalGroup X (f e₀)) :
    hf.liftEndpoint e₀ (γ * γ') = hf.deckTransformation e₀ γ' • hf.liftEndpoint e₀ γ := by
  change (hf.isCoveringMap.monodromy (Path.Homotopic.Quotient.trans
    (FundamentalGroup.toPath γ') (FundamentalGroup.toPath γ)) ⟨e₀, rfl⟩ : E) = _
  rw [hf.isCoveringMap.monodromy_trans_apply]
  have h := hf.deckTransformation_smul e₀ γ'
  unfold liftEndpoint at h ⊢
  rw [← hf.monodromy_smul (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ (hf.deckTransformation e₀ γ')]
  congr 2
  exact Subtype.ext h.symm

lemma deckTransformation_mul (γ γ' : FundamentalGroup X (f e₀)) :
    hf.deckTransformation e₀ (γ * γ') = hf.deckTransformation e₀ γ' * hf.deckTransformation e₀ γ :=
  hf.deckTransformation_eq_of_smul_eq e₀ (by rw [mul_smul, hf.deckTransformation_smul e₀ γ, hf.liftEndpoint_mul])

def deckTransformationHom : FundamentalGroup X (f e₀) →* Gᵐᵒᵖ where
  toFun γ := MulOpposite.op (hf.deckTransformation e₀ γ)
  map_one' := by
    rw [MulOpposite.op_eq_one_iff]
    apply hf.deckTransformation_eq_of_smul_eq
    rw [one_smul]
    change e₀ = (hf.isCoveringMap.monodromy (Path.Homotopic.Quotient.refl (f e₀)) ⟨e₀, rfl⟩ : E)
    rw [hf.isCoveringMap.monodromy_refl]; rfl
  map_mul' γ γ' := by rw [hf.deckTransformation_mul, MulOpposite.op_mul]

lemma deckTransformationHom_apply (γ : FundamentalGroup X (f e₀)) :
    hf.deckTransformationHom e₀ γ = MulOpposite.op (hf.deckTransformation e₀ γ) := rfl

def liftLoop (γ : Path (f e₀) (f e₀)) : Path e₀ (hf.deckTransformation e₀ ⟦γ⟧ • e₀) where
  toContinuousMap := hf.isCoveringMap.liftPath γ e₀ γ.source
  source' := hf.isCoveringMap.liftPath_zero γ e₀ γ.source
  target' := (hf.deckTransformation_smul e₀ ⟦γ⟧).symm

lemma deckTransformationHom_injective [SimplyConnectedSpace E] : Function.Injective (hf.deckTransformationHom e₀) := by
  intro γ γ' h
  simp only [deckTransformationHom_apply, MulOpposite.op_inj] at h
  induction γ using Quotient.inductionOn with | h γ =>
  induction γ' using Quotient.inductionOn with | h γ' =>
  have hΓ : Path.Homotopic (hf.liftLoop e₀ γ)
      ((hf.liftLoop e₀ γ').cast rfl (congrArg (· • e₀) h)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H⟩ := hΓ.map ⟨f, hf.isCoveringMap.continuous⟩
  have eP : ((hf.liftLoop e₀ γ).map hf.isCoveringMap.continuous).toContinuousMap =
      γ.toContinuousMap := by
    ext t; exact congr_fun (hf.isCoveringMap.liftPath_lifts γ e₀ γ.source) t
  have eQ : (((hf.liftLoop e₀ γ').cast rfl (congrArg (· • e₀) h)).map
      hf.isCoveringMap.continuous).toContinuousMap = γ'.toContinuousMap := by
    ext t; exact congr_fun (hf.isCoveringMap.liftPath_lifts γ' e₀ γ'.source) t
  unfold Path.Homotopy at H
  rw [eP, eQ] at H
  exact Quotient.sound ⟨H⟩

lemma deckTransformationHom_surjective [PathConnectedSpace E] : Function.Surjective (hf.deckTransformationHom e₀) := by
  intro g
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
  let Γ : Path e₀ (g • e₀) := PathConnectedSpace.somePath e₀ (g • e₀)
  let γ : Path (f e₀) (f e₀) :=
    (Γ.map hf.isCoveringMap.continuous).cast rfl (hf.apply_smul g e₀).symm
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
  rw [deckTransformationHom_apply, hf.deckTransformation_eq_of_smul_eq e₀]
  change g • e₀ = hf.isCoveringMap.liftPath γ e₀ γ.source 1
  have : (Γ : C(unitInterval, E)) = hf.isCoveringMap.liftPath γ e₀ γ.source :=
    (hf.isCoveringMap.eq_liftPath_iff' _).mpr ⟨rfl, Γ.source⟩
  rw [← this]
  exact Γ.target.symm

def fundamentalGroupMulEquiv [SimplyConnectedSpace E] : FundamentalGroup X (f e₀) ≃* Gᵐᵒᵖ :=
  MulEquiv.ofBijective (hf.deckTransformationHom e₀) ⟨hf.deckTransformationHom_injective e₀, hf.deckTransformationHom_surjective e₀⟩

lemma fundamentalGroupMulEquiv_apply [SimplyConnectedSpace E] (γ : FundamentalGroup X (f e₀)) :
    hf.fundamentalGroupMulEquiv e₀ γ = MulOpposite.op (hf.deckTransformation e₀ γ) := rfl

lemma deckTransformation_mk_map (g : G) (Γ : Path e₀ (g • e₀)) :
    hf.deckTransformation e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Γ.map hf.isCoveringMap.continuous).cast rfl (hf.apply_smul g e₀).symm))) = g := by
  rw [hf.deckTransformation_eq_of_smul_eq e₀]
  change g • e₀ = hf.isCoveringMap.liftPath _ e₀ _ 1
  have : (Γ : C(unitInterval, E)) = hf.isCoveringMap.liftPath
      (((Γ.map hf.isCoveringMap.continuous).cast rfl (hf.apply_smul g e₀).symm : Path _ _) :
        C(unitInterval, X)) e₀ (Path.source _) :=
    (hf.isCoveringMap.eq_liftPath_iff' _).mpr ⟨rfl, Γ.source⟩
  rw [← this]
  exact Γ.target.symm

end IsQuotientCoveringMap

namespace IsAddQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [AddGroup G] [AddAction G E]
  {f : E → X} (hf : IsAddQuotientCoveringMap f G)
include hf

lemma isQuotientCoveringMap_multiplicative : IsQuotientCoveringMap f (Multiplicative G) where
  toIsQuotientMap := hf.toIsQuotientMap
  continuous_const_smul g := by
    have := hf.toContinuousConstVAdd
    exact continuous_const_vadd (Multiplicative.toAdd g)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [hf.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨Multiplicative.ofAdd a, ha⟩
    · rintro ⟨g, hg⟩; exact ⟨Multiplicative.toAdd g, hg⟩
  disjoint e := by
    obtain ⟨U, hU, h⟩ := hf.disjoint e
    exact ⟨U, hU, fun g hg => by
      have := h (Multiplicative.toAdd g) hg
      exact toAdd_eq_zero.mp this⟩

variable (e₀ : E)

def fundamentalGroupMulEquiv [SimplyConnectedSpace E] :
    FundamentalGroup X (f e₀) ≃* (Multiplicative G)ᵐᵒᵖ :=
  hf.isQuotientCoveringMap_multiplicative.fundamentalGroupMulEquiv e₀

end IsAddQuotientCoveringMap

namespace IsAddQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [AddCommGroup G] [AddAction G E]
  {f : E → X} (hf : IsAddQuotientCoveringMap f G) (e₀ : E)
include hf

def fundamentalGroupMulEquivOfComm [SimplyConnectedSpace E] :
    FundamentalGroup X (f e₀) ≃* Multiplicative G :=
  (hf.fundamentalGroupMulEquiv e₀).trans (MulOpposite.opMulEquiv (M := Multiplicative G)).symm

lemma fundamentalGroupMulEquivOfComm_mk_map [SimplyConnectedSpace E] (a : G) (Γ : Path e₀ (a +ᵥ e₀)) :
    hf.fundamentalGroupMulEquivOfComm e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Γ.map hf.isQuotientCoveringMap_multiplicative.isCoveringMap.continuous).cast rfl
        (hf.isQuotientCoveringMap_multiplicative.apply_smul (Multiplicative.ofAdd a) e₀).symm))) =
      Multiplicative.ofAdd a := by
  change MulOpposite.unop (MulOpposite.op (hf.isQuotientCoveringMap_multiplicative.deckTransformation e₀ _)) = _
  rw [MulOpposite.unop_op]
  exact hf.isQuotientCoveringMap_multiplicative.deckTransformation_mk_map e₀ (Multiplicative.ofAdd a) Γ

end IsAddQuotientCoveringMap
