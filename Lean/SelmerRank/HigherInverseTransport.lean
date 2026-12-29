import SelmerRank.HigherQuadricSoluble
import SelmerRank.HigherPfaffianSoluble
import SelmerRank.KummerLocalComparison
import SelmerRank.HigherQuadricKummer
import SelmerRank.HigherPfaffianKummer

/-! Recover the cocycle of a geometric transporter, including local
constancy and the rational orbit comparison for equal cocycles. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups Topology
namespace SelmerRank.HigherSiegel

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}
    {G₀ G V₀ V : Type} [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V]
    (D : TranslationData W m G₀ G V₀ V)

theorem inverse_transporter (x : V₀) (t : G) (ht : t • D.v = D.base x)
    (hfix : ∀ σ, D.γ σ t • D.v = D.base x)
    (hmul : ∀ σ τ, D.γ (σ*τ) t = D.γ σ (D.γ τ t))
    (hlc : IsLocallyConstant (fun σ => D.γ σ t)) :
    ∃ c : TorsionCocycle W m, Transporter D c x t := by
  let s (σ : GaloisAut K) : MulAction.stabilizer G D.v :=
    ⟨t⁻¹ * D.γ σ t,by
      rw [MulAction.mem_stabilizer_iff,mul_smul,hfix,←ht,inv_smul_smul]⟩
  let P := fun σ => D.ρ.symm (s σ)
  have hP (σ) : (D.ρ (P σ)).val = t⁻¹ * D.γ σ t :=
    congrArg Subtype.val (D.ρ.apply_symm_apply _)
  have hs : IsLocallyConstant s := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    exact (hlc.eventually_eq σ).mono fun τ he => Subtype.ext (congrArg (t⁻¹ * ·) he)
  refine ⟨⟨fun σ => (P σ).val,hs.comp (fun u => (D.ρ.symm u).val),
    fun σ => (P σ).property,fun σ τ => ?_⟩,ht,fun σ => ?_⟩
  · let Q : GeometricTorsion W m := ⟨galoisPointMap W σ (P τ).val,
      by rw [←map_nsmul,(P τ).property,map_zero]⟩
    have he : P (σ*τ) = torsionAdd (P σ) Q := by
      apply D.ρ.injective
      apply Subtype.ext
      rw [D.add,hP,hP,←D.galois σ (P τ),hP,hmul,map_mul,map_inv]
      group
    exact congrArg Subtype.val he
  · change D.γ σ t = t * (D.ρ (P σ)).val
    rw [hP,mul_inv_cancel_left]

theorem transporter_same {c : TorsionCocycle W m} {x y : V₀} {t u : G}
    (h : Transporter D c x t) (h' : Transporter D c y u)
    (hb : Function.Injective D.base) (hfixed : ∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j) :
    y ∈ MulAction.orbit G₀ x := by
  obtain ⟨g,hg,_⟩ := transporter_back D h h' hb hfixed (torsionZero W m)
    (fun σ => by simp [coboundary,torsionZero])
  exact ⟨g,hg.1⟩

section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

variable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure K
local notation "V" => (W⁄L)

omit [CharZero K] in
theorem quadric_gal_lc (g : GroupFour L) :
    IsLocallyConstant (fun σ : GaloisAut K => liftGroup σ.toRingHom g) := by
  obtain ⟨u,rfl⟩ := project_surjective g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h₁ : ∀ᶠ τ in 𝓝 σ, ∀ i j, τ (u.val.1.val i j) = σ (u.val.1.val i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant _).eventually_eq σ
  have h₂ : ∀ᶠ τ in 𝓝 σ, ∀ i j, τ (u.val.2.val i j) = σ (u.val.2.val i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant _).eventually_eq σ
  filter_upwards [h₁,h₂] with τ h₁ h₂
  apply congrArg project
  apply Subtype.ext
  exact Prod.ext (Units.ext (Matrix.ext h₁)) (Units.ext (Matrix.ext h₂))

theorem quadric_inverse_transporter (x : Fin 20 → K) (t : GroupFour L)
    (ht : t • (actualTranslationFour W).v = (actualTranslationFour W).base x) :
    ∃ c : TorsionCocycle W 4, Transporter (actualTranslationFour W) c x t := by
  refine inverse_transporter _ x t ht (fun σ => ?_) (fun σ τ => ?_) (quadric_gal_lc t)
  · have e := QuadricAdelicAction.smul_map σ.toRingHom t (SectionKernel.quadricSection (V).a₄ (V).a₆)
    rw [quadric_section_galois W σ, show t • SectionKernel.quadricSection (V).a₄ (V).a₆ =
      algebraMap K L ∘ x from ht] at e
    exact e.symm.trans (funext fun i => σ.commutes (x i))
  · exact (quadric_lift_comp τ.toRingHom σ.toRingHom t).symm

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

variable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure K
local notation "V" => (W⁄L)

omit [CharZero K] in
theorem pfaffian_gal_lc (g : GroupFive L) :
    IsLocallyConstant (fun σ : GaloisAut K => liftGroup σ.toRingHom g) := by
  obtain ⟨u,rfl⟩ := project_surjective g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h₁ : ∀ᶠ τ in 𝓝 σ, ∀ i j, τ (u.val.1.val i j) = σ (u.val.1.val i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant _).eventually_eq σ
  have h₂ : ∀ᶠ τ in 𝓝 σ, ∀ i j, τ (u.val.2.val i j) = σ (u.val.2.val i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant _).eventually_eq σ
  filter_upwards [h₁,h₂] with τ h₁ h₂
  apply congrArg project
  apply Subtype.ext
  exact Prod.ext (Units.ext (Matrix.ext h₁)) (Units.ext (Matrix.ext h₂))

theorem pfaffian_inverse_transporter (x : Fin 50 → K) (t : GroupFive L)
    (ht : t • (actualTranslationFive W).v = (actualTranslationFive W).base x) :
    ∃ c : TorsionCocycle W 5, Transporter (actualTranslationFive W) c x t := by
  refine inverse_transporter _ x t ht (fun σ => ?_) (fun σ τ => ?_) (pfaffian_gal_lc t)
  · have e := PfaffianAdelicAction.smul_map σ.toRingHom t (SectionKernel.pfaffianSection (V).a₄ (V).a₆)
    rw [pfaffian_section_galois W σ, show t • SectionKernel.pfaffianSection (V).a₄ (V).a₆ =
      algebraMap K L ∘ x from ht] at e
    exact e.symm.trans (funext fun i => σ.commutes (x i))
  · exact (pfaffian_lift_comp τ.toRingHom σ.toRingHom t).symm

end Five

section FourInvariants
open QuadricWeilGroup HigherWeilNormalized
attribute [local instance] QuadricAdelicAction.action
variable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure K

theorem quadric_inverse_invariants (x : Fin 20 → K)
    (hz : invFour x 0 = W.a₄) (hy : invFour x 1 = W.a₆) :
    ∃ (c : TorsionCocycle W 4) (t : GroupFour L), Transporter (actualTranslationFour W) c x t := by
  let φ := algebraMap K L
  have hd : regular (invFour x) := by
    rw [regular,hz,hy]
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have h : quadricDiscriminant (φ ∘ x) ≠ 0 := by
    change quadricDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←quadricDiscriminant_map]
    exact (map_ne_zero φ).mpr (discr_four x hd)
  obtain ⟨t,ht⟩ := pencil_geometric _ h
  rw [HigherRecord.invariant_four_map,sectionFour,Function.comp_apply,Function.comp_apply,hz,hy] at ht
  obtain ⟨c,hc⟩ := quadric_inverse_transporter W x t ht
  exact ⟨c,t,hc⟩

end FourInvariants

section FiveInvariants
open PfaffianWeilGroup HigherWeilNormalized
attribute [local instance] PfaffianAdelicAction.action
variable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure K

theorem pfaffian_inverse_invariants (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (x : Fin 50 → K)
    (hz : invFive hD N₀ x 0 = W.a₄) (hy : invFive hD N₀ x 1 = W.a₆) :
    ∃ (c : TorsionCocycle W 5) (t : GroupFive L), Transporter (actualTranslationFive W) c x t := by
  let φ := algebraMap K L
  have hd : regular (invFive hD N₀ x) := by
    rw [regular,hz,hy]
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have h : pfaffianDiscriminant (φ ∘ x) ≠ 0 := by
    change pfaffianDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←pfaffianDiscriminant_map]
    exact (map_ne_zero φ).mpr (discr_five hD N₀ x hd)
  obtain ⟨t,z,ht⟩ := pfaffian_geometric hB _ h
  have e : z = φ ∘ invFive hD N₀ x := by
    rw [←invariant_five_map,←ht,invFive_act hInv hD N₀,invFive_section]
  rw [e,sectionFive,Function.comp_apply,Function.comp_apply,hz,hy] at ht
  obtain ⟨c,hc⟩ := pfaffian_inverse_transporter W x t ht
  exact ⟨c,t,hc⟩

end FiveInvariants

section quadric
open QuadricWeilGroup HigherLocalModels
attribute [local instance] QuadricAdelicAction.action
variable {E : Type} [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "B" => (W⁄(AlgebraicClosure E))
local notation "φ" => algebraMap E (AlgebraicClosure E)

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem quadric_point_local (R : ExtensionGeometricPoints (L:=E) W) (σ : GaloisAut E) :
    σ.toRingHom ∘ quadricPoint B R = quadricPoint B (extensionGaloisMap W σ R) := by
  cases R with
  | zero =>
    change σ.toRingHom ∘ ![0,0,0,1] = ![0,0,0,1]
    funext j
    fin_cases j <;> simp
  | some x y h =>
    change σ.toRingHom ∘ ![1,x,y,x^2] = ![1,σ x,σ y,(σ x)^2]
    funext j
    fin_cases j <;> simp

theorem quadric_inverse_local (c : TorsionCocycle W 4) (x : Fin 20 → K)
    (t : GroupFour (AlgebraicClosure K)) (ht : Transporter (actualTranslationFour W) c x t)
    (hx : solubleFour (algebraMap K E ∘ x)) : LocalKummerCondition W i c := by
  obtain ⟨u,hu,hp⟩ := hx
  let g := liftGroup i.toRingHom t
  have hg := quadric_local_translate W i c x t ht
  obtain ⟨v,hv⟩ := moves_four_exists g⁻¹ (φ ∘ u)
  have he := moves_four_point hv _ ((quadric_point_map φ _ u).mpr hp)
  rw [←hg,inv_smul_smul] at he
  have hn : φ ∘ u ≠ 0 := fun h => hu (funext fun j => (algebraMap E (AlgebraicClosure E)).injective ((congrFun h j).trans (map_zero φ).symm))
  obtain ⟨R,a,ha,hR⟩ := quadric_point_onto B v (moves_four_nonzero hv hn) he
  obtain ⟨b,hb,r,hr,eq⟩ := hv
  have hmove : MovesFour g (quadricPoint B R) (φ ∘ u) := by
    rw [←inv_inv g]
    exact moves_four_inv ⟨b,hb,r*a,mul_ne_zero hr ha,by rw [eq,hR,smul_smul]⟩
  refine (localKummerCondition_iff_coboundary W i c).mpr ⟨-R,fun σ => ?_⟩
  have hσ := moves_four_map σ.toRingHom hmove
  rw [quadric_point_local W R σ, show σ.toRingHom ∘ (φ ∘ u) = φ ∘ u from
    funext fun j => σ.commutes (u j),show liftGroup σ.toRingHom g = g * _ from
      quadric_local_twist W i c x t ht σ] at hσ
  have h := moves_four_mul (moves_four_inv hmove) hσ
  rw [inv_mul_cancel_left,quadricCocycle,quadric_rho_extension W i] at h
  have h₀ := quadric_motion_unique B (quadric_rho_motion B _ _) h
  rw [map_neg,neg_sub_neg]
  exact eq_sub_of_add_eq h₀

end quadric

section pfaffian
open PfaffianWeilGroup HigherLocalModels
attribute [local instance] PfaffianAdelicAction.action
variable {E : Type} [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "B" => (W⁄(AlgebraicClosure E))
local notation "φ" => algebraMap E (AlgebraicClosure E)

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem pfaffian_point_local (R : ExtensionGeometricPoints (L:=E) W) (σ : GaloisAut E) :
    σ.toRingHom ∘ pfaffianPoint B R = pfaffianPoint B (extensionGaloisMap W σ R) := by
  cases R with
  | zero =>
    change σ.toRingHom ∘ ![0,0,0,0,1] = ![0,0,0,0,1]
    funext j
    fin_cases j <;> simp
  | some x y h =>
    change σ.toRingHom ∘ ![1,x,y,x^2,x*y] = ![1,σ x,σ y,(σ x)^2,σ x*σ y]
    funext j
    fin_cases j <;> simp

theorem pfaffian_inverse_local (c : TorsionCocycle W 5) (x : Fin 50 → K)
    (t : GroupFive (AlgebraicClosure K)) (ht : Transporter (actualTranslationFive W) c x t)
    (hx : solubleFive (algebraMap K E ∘ x)) : LocalKummerCondition W i c := by
  obtain ⟨u,hu,hp⟩ := hx
  let g := liftGroup i.toRingHom t
  have hg := pfaffian_local_translate W i c x t ht
  obtain ⟨v,hv⟩ := moves_five_exists g⁻¹ (φ ∘ u)
  have he := moves_five_point hv _ ((pfaffian_point_map φ _ u).mpr hp)
  rw [←hg,inv_smul_smul] at he
  have hn : φ ∘ u ≠ 0 := fun h => hu (funext fun j => (algebraMap E (AlgebraicClosure E)).injective ((congrFun h j).trans (map_zero φ).symm))
  obtain ⟨R,a,ha,hR⟩ := pfaffian_point_onto B v (moves_five_nonzero hv hn) he
  obtain ⟨b,hb,r,hr,eq⟩ := hv
  have hmove : MovesFive g (pfaffianPoint B R) (φ ∘ u) := by
    rw [←inv_inv g]
    exact moves_five_inv ⟨b,hb,r*a,mul_ne_zero hr ha,by rw [eq,hR,smul_smul]⟩
  refine (localKummerCondition_iff_coboundary W i c).mpr ⟨-R,fun σ => ?_⟩
  have hσ := moves_five_map σ.toRingHom hmove
  rw [pfaffian_point_local W R σ, show σ.toRingHom ∘ (φ ∘ u) = φ ∘ u from
    funext fun j => σ.commutes (u j),show liftGroup σ.toRingHom g = g * _ from
      pfaffian_local_twist W i c x t ht σ] at hσ
  have h := moves_five_mul (moves_five_inv hmove) hσ
  rw [inv_mul_cancel_left,pfaffianCocycle,pfaffian_rho_extension W i] at h
  have h₀ := pfaffian_motion_unique B (pfaffian_rho_motion B _ _) h
  rw [map_neg,neg_sub_neg]
  exact eq_sub_of_add_eq h₀

end pfaffian

end SelmerRank.HigherSiegel
