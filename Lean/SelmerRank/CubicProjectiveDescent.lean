import SelmerRank.CubicAbsoluteDescent
import SelmerRank.CubicSplit

/-! A stable projective point or hyperplane removes the scalar ambiguity
of a PGL₃ cocycle. The argument applies to the actual ternary cubic
transport, without assuming a local-to-global principle for PGL₃. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section

open Matrix Filter WeierstrassCurve
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.CubicProjectiveDescent
open CubicRational (gal)
open CubicAbsoluteDescent

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)
local notation "D" => GL (Fin 3) Ω
local notation "V" => Fin 3 → Ω

def StableLine (a : Γ → G) : Prop :=
  ∃ x : V, x ≠ 0 ∧ ∀ σ : Γ, ∃ B : D,
    ProjGenLinGroup.mk B = a σ ∧ ∃ u : Ωˣ,
      B.val *ᵥ (fun i => σ (x i)) = (u:Ω) • x

def StableCovector (a : Γ → G) : Prop :=
  ∃ x : V, x ≠ 0 ∧ ∀ σ : Γ, ∃ B : D,
    ProjGenLinGroup.mk B = a σ ∧ ∃ u : Ωˣ,
      x ᵥ* B.val = (u:Ω) • (fun i => σ (x i))

def Trivial (a : Γ → G) : Prop := ∃ g : G, ∀ σ : Γ, g⁻¹ * gal σ g = a σ

theorem mul_scalar {F : Type} [Field F] (B : GL (Fin 3) F) (u : Fˣ) :
    (B * GeneralLinearGroup.scalar (Fin 3) u).val = (u:F) • B.val := by
  have hs : (GeneralLinearGroup.scalar (Fin 3) u).val =
      (u:F) • (1:Matrix (Fin 3) (Fin 3) F) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Units.val_mul, hs, mul_smul_comm, mul_one]

/-- A linear condition on a representative that singles out one lift
and is preserved by the twisted product gives a genuine GL₃ cocycle. -/
theorem trivial_of_lift [CharZero K] (a : Γ → G) (hla : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ))
    (P : Γ → D → Prop) (hlp : ∀ B, IsLocallyConstant (fun σ => P σ B))
    (hex : ∀ σ, ∃ B, ProjGenLinGroup.mk B = a σ ∧ P σ B)
    (hu : ∀ σ B C, ProjGenLinGroup.mk B = ProjGenLinGroup.mk C → P σ B → P σ C → B = C)
    (hm : ∀ σ τ B C, P σ B → P τ C → P (σ*τ) (B * GeneralLinearGroup.map σ.toRingHom C)) :
    Trivial a := by
  choose b hb hp using hex
  have hl : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hla.eventually_eq σ,(hlp (b σ)).eventually_eq σ] with τ he h
    exact hu τ _ _ (by rw [hb,hb,he]) (hp τ) (h.symm ▸ hp σ)
  have hmul (σ τ : Γ) : b (σ*τ) = b σ * GeneralLinearGroup.map σ.toRingHom (b τ) := by
    apply hu _ _ _ _ (hp _) (hm σ τ _ _ (hp σ) (hp τ))
    rw [hb,ha,map_mul,hb,←ProjGenLinGroup.map_mk,hb]
    rfl
  obtain ⟨g,hg⟩ := hilbert90 b hl hmul
  refine ⟨ProjGenLinGroup.mk g,?_⟩
  intro σ
  rw [gal,ProjGenLinGroup.map_mk,←map_inv,←map_mul,hg,hb]

theorem normalized_unique {B C : D} (h : ProjGenLinGroup.mk B = ProjGenLinGroup.mk C)
    (F : D → V)
    (hf : ∀ u : Ωˣ, F (B * GeneralLinearGroup.scalar (Fin 3) u) = (u:Ω) • F B)
    (hne : F B ≠ 0) (he : F B = F C) : B = C := by
  obtain ⟨u,rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  rw [hf] at he
  have hu : u = 1 := Units.ext ((smul_left_injective Ω hne)
    (he.symm.trans (one_smul Ω _).symm))
  rw [hu,map_one,mul_one]

theorem trivial_of_line [CharZero K] (a : Γ → G) (hla : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) (h : StableLine a) : Trivial a := by
  obtain ⟨x,hx,h⟩ := h
  let P := fun (σ : Γ) (B : D) => B.val *ᵥ (fun i => σ (x i)) = x
  apply trivial_of_lift a hla ha P
  · intro B
    exact (eval_lc x).comp (fun y => B.val *ᵥ y = x)
  · intro σ
    obtain ⟨B,hB,u,hu⟩ := h σ
    refine ⟨B * GeneralLinearGroup.scalar (Fin 3) u⁻¹,?_,?_⟩
    · exact (ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u⁻¹,rfl⟩).symm.trans hB
    · unfold P
      rw [mul_scalar,Matrix.smul_mulVec,hu,smul_smul,Units.inv_mul,one_smul]
  · intro σ B C hbc hb hc
    exact normalized_unique hbc (fun A => A.val *ᵥ (fun i => σ (x i)))
      (fun u => by rw [mul_scalar,Matrix.smul_mulVec]) (hb.symm ▸ hx) (hb.trans hc.symm)
  · intro σ τ B C hb hc
    change (B.val*C.val.map σ.toRingHom) *ᵥ (fun i => σ (τ (x i))) = x
    have he : C.val.map σ.toRingHom *ᵥ (fun i => σ (τ (x i))) = (fun i => σ (x i)) := by
      funext i
      exact (σ.toRingHom.map_mulVec C.val (fun j => τ (x j)) i).symm.trans
        (congrArg σ (congrFun hc i))
    rw [←Matrix.mulVec_mulVec,he]
    exact hb

theorem trivial_of_covector [CharZero K] (a : Γ → G) (hla : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) (h : StableCovector a) : Trivial a := by
  obtain ⟨x,hx,h⟩ := h
  let P := fun (σ : Γ) (B : D) => x ᵥ* B.val = (fun i => σ (x i))
  apply trivial_of_lift a hla ha P
  · intro B
    exact (eval_lc x).comp (fun y => x ᵥ* B.val = y)
  · intro σ
    obtain ⟨B,hB,u,hu⟩ := h σ
    refine ⟨B * GeneralLinearGroup.scalar (Fin 3) u⁻¹,?_,?_⟩
    · exact (ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u⁻¹,rfl⟩).symm.trans hB
    · unfold P
      rw [mul_scalar,Matrix.vecMul_smul,hu,smul_smul,Units.inv_mul,one_smul]
  · intro σ B C hbc hb hc
    have hn : x ᵥ* B.val ≠ 0 := by
      intro h0
      apply hx
      funext i
      apply σ.injective
      rw [←congrFun hb i,h0,Pi.zero_apply,map_zero]
    exact normalized_unique hbc (fun A => x ᵥ* A.val)
      (fun u => by rw [mul_scalar,Matrix.vecMul_smul]) hn (hb.trans hc.symm)
  · intro σ τ B C hb hc
    change x ᵥ* (B.val*C.val.map σ.toRingHom) = (fun i => σ (τ (x i)))
    unfold P at hb
    rw [←Matrix.vecMul_vecMul,hb]
    funext i
    exact (σ.toRingHom.map_vecMul C.val x i).symm.trans (congrArg σ (congrFun hc i))

theorem line_of_trivial (a : Γ → G) (h : Trivial a) : StableLine a := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective g
  let e : V := fun _ => 1
  let x := (B⁻¹).val *ᵥ e
  have hx : B.val *ᵥ x = e := by
    rw [show x = _ from rfl,Matrix.mulVec_mulVec,Units.mul_inv,one_mulVec]
  have hn : x ≠ 0 := by
    intro he
    rw [he,mulVec_zero] at hx
    exact zero_ne_one (congrFun hx 0)
  refine ⟨x,hn,?_⟩
  intro σ
  refine ⟨B⁻¹*GeneralLinearGroup.map σ.toRingHom B,?_,1,?_⟩
  · rw [map_mul,map_inv,←ProjGenLinGroup.map_mk]
    exact hg σ
  have he : B.val.map σ.toRingHom *ᵥ (fun i => σ (x i)) = e := by
    funext i
    exact (σ.toRingHom.map_mulVec B.val x i).symm.trans
      ((congrArg σ (congrFun hx i)).trans (map_one σ))
  change ((B⁻¹).val*B.val.map σ.toRingHom) *ᵥ (fun i => σ (x i)) = (1:Ω) • x
  rw [←Matrix.mulVec_mulVec,he,one_smul]

theorem trivial_iff_stable [CharZero K] (a : Γ → G) (hla : IsLocallyConstant a)
    (ha : ∀ σ τ : Γ, a (σ*τ) = a σ * gal σ (a τ)) :
    Trivial a ↔ StableLine a ∨ StableCovector a :=
  ⟨fun h => Or.inl (line_of_trivial a h),
    fun h => Or.elim h (trivial_of_line a hla ha) (trivial_of_covector a hla ha)⟩

open CubicDescent

theorem split_iff_stable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (c : TorsionCocycle W 3) :
    Split W c ↔ StableLine (projectiveCocycle W c) ∨ StableCovector (projectiveCocycle W c) :=
  trivial_iff_stable _ (projectiveCocycle_lc W c) (projectiveCocycle_mul W c)

theorem image_iff_stable [CharZero K] (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (c : TorsionCocycle W 3) :
    (∃ (f : TernaryCubic K) (t : SectionTransport W f), orbitClass W t = cocycleClass c) ↔
      StableLine (projectiveCocycle W c) ∨ StableCovector (projectiveCocycle W c) :=
  (image_iff_split W c).trans (split_iff_stable W c)

def localCocycle {M : Type} [Field M] [Algebra K M]
    (i : Ω →ₐ[K] AlgebraicClosure M) (a : Γ → G) (σ : GaloisAut M) :
    PGL(Fin 3,AlgebraicClosure M) :=
  ProjGenLinGroup.map i.toRingHom (a (restriction i σ))

theorem local_line {M : Type} [Field M] [Algebra K M]
    (i : Ω →ₐ[K] AlgebraicClosure M) (a : Γ → G) (h : SplitAt i a) :
    StableLine (localCocycle i a) := line_of_trivial _ h

section Selmer
variable [NumberField K] (p : Pair K)

theorem local_lines_of_selmer (c : TorsionCocycle (shortCurve p) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3) :
    (∀ v : FinitePrime K, StableLine (localCocycle (finitePlaceEmbedding v)
      (projectiveCocycle (shortCurve p) c))) ∧
    (∀ v : NumberField.InfinitePlace K, StableLine (localCocycle (infinitePlaceEmbedding v)
      (projectiveCocycle (shortCurve p) c))) := by
  have h := locallySplit_of_selmer p c hc
  exact ⟨fun v => local_line _ _ (h.1 v), fun v => local_line _ _ (h.2 v)⟩

/-- The global condition still required for the normalized soluble fiber.
A Selmer class has the corresponding local lines by `local_lines_of_selmer`. -/
theorem soluble_image_iff_stable (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (c : TorsionCocycle (shortCurve p) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3) :
    (∃ (f : TernaryCubic K) (t : SectionTransport (shortCurve p) f)
      (hd : ternaryCubicDiscriminant f.coordinates ≠ 0),
      cubicNormalizedPair f hd = p ∧ (∀ v, (cubicAdelicModel f v).HasPoint) ∧
      (∀ v : NumberField.InfinitePlace K,
        (CubicRational.baseChange (algebraMap K v.Completion) f).HasPoint) ∧
      orbitClass (shortCurve p) t = cocycleClass c) ↔
      StableLine (projectiveCocycle (shortCurve p) c) ∨
        StableCovector (projectiveCocycle (shortCurve p) c) :=
  (soluble_image_iff_split v₀ hInv p c hc).trans (split_iff_stable _ _)

end Selmer

end SelmerRank.CubicProjectiveDescent
