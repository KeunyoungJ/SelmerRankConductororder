import SelmerRank.QuarticRootPermutations
import SelmerRank.FiniteGaloisActionFields

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups Topology

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

def quarticInvariantFiber (A B : K) : Set (BinaryQuartic K) :=
  {f | f.normalizedA=A ∧ f.normalizedB=B ∧ f.nonsingular}

theorem BinaryQuartic.normalizedA_map (f : BinaryQuartic K) :
    (f.map j).normalizedA=j f.normalizedA := by
  simp [BinaryQuartic.normalizedA,f.map_I,map_div₀,map_neg,map_ofNat]

theorem BinaryQuartic.normalizedB_map (f : BinaryQuartic K) :
    (f.map j).normalizedB=j f.normalizedB := by
  simp [BinaryQuartic.normalizedB,f.map_J,map_div₀,map_neg,map_ofNat]

theorem trivialQuartic_map {F S : Type} [Field F] [Field S] (φ : F→+*S) (A B : F) :
    (trivialQuartic A B).map φ=trivialQuartic (φ A) (φ B) := by
  simp [trivialQuartic,BinaryQuartic.map,map_mul,map_ofNat]

theorem quarticInvariantFiber_transport (A B : K) (f : quarticInvariantFiber A B) :
    ∃ g : GL (Fin 2) L, (f.val.map j).transform g.val=(trivialQuartic A B).map j := by
  obtain ⟨g,hg⟩ := (f.val.map j).exists_geometric_normalization
    ((f.val.map_nonsingular j).mpr f.property.2.2)
  refine ⟨g,?_⟩
  rw [hg,f.val.normalizedA_map,f.val.normalizedB_map,f.property.1,f.property.2.1,trivialQuartic_map]

def quarticTransport {A B : K} (f : quarticInvariantFiber A B) : GL (Fin 2) L :=
  (quarticInvariantFiber_transport A B f).choose

theorem quarticTransport_spec {A B : K} (f : quarticInvariantFiber A B) :
    (f.val.map j).transform (quarticTransport f).val=(trivialQuartic A B).map j :=
  (quarticInvariantFiber_transport A B f).choose_spec

abbrev CanonicalQuarticRoots (A B : K) := ((trivialQuartic A B).map j).projectiveRoots

def quarticTransportRoots {A B : K} (f : quarticInvariantFiber A B) :
    CanonicalQuarticRoots A B ≃ (f.val.map j).projectiveRoots :=
  (projectiveLineGLEquiv (quarticTransport f)).subtypeEquiv (fun p=>by
    change p∈((trivialQuartic A B).map j).projectiveRoots ↔
      projectiveLineGLMap (quarticTransport f) p∈(f.val.map j).projectiveRoots
    rw [← quarticTransport_spec f]
    exact (f.val.map j).mem_projectiveRoots_transform (quarticTransport f) p)

theorem quarticTransportRoots_apply {A B : K} (f : quarticInvariantFiber A B)
    (p : CanonicalQuarticRoots A B) :
    (quarticTransportRoots f p).val=projectiveLineGLMap (quarticTransport f) p.val := rfl

theorem quarticTransportRoots_symm_apply {A B : K} (f : quarticInvariantFiber A B)
    (p : (f.val.map j).projectiveRoots) :
    ((quarticTransportRoots f).symm p).val=projectiveLineGLMap (quarticTransport f)⁻¹ p.val := rfl

theorem canonicalQuarticRoots_card {A B : K} (h : (trivialQuartic A B).nonsingular) :
    Finite (CanonicalQuarticRoots A B) ∧ Nat.card (CanonicalQuarticRoots A B)=4 :=
  ((trivialQuartic A B).map j).projectiveRoots_card ((BinaryQuartic.map_nonsingular _ j).mpr h)

def quarticTransportPerm {A B : K} (f : quarticInvariantFiber A B) :
    GaloisAut K →* Equiv.Perm (CanonicalQuarticRoots A B) where
  toFun σ := (quarticTransportRoots f).trans ((f.val.rootGaloisEquiv σ).trans (quarticTransportRoots f).symm)
  map_one' := by
    ext p : 1
    change (quarticTransportRoots f).symm (f.val.rootGaloisPerm 1 (quarticTransportRoots f p))=p
    rw [map_one]
    exact (quarticTransportRoots f).symm_apply_apply p
  map_mul' σ τ := by
    ext p : 1
    change (quarticTransportRoots f).symm (f.val.rootGaloisPerm (σ*τ) (quarticTransportRoots f p))=
      (quarticTransportRoots f).symm (f.val.rootGaloisPerm σ
        (quarticTransportRoots f ((quarticTransportRoots f).symm
          (f.val.rootGaloisPerm τ (quarticTransportRoots f p)))))
    rw [map_mul,Equiv.apply_symm_apply]
    rfl

theorem quarticTransportPerm_apply {A B : K} (f : quarticInvariantFiber A B)
    (σ : GaloisAut K) (p : CanonicalQuarticRoots A B) :
    (quarticTransportPerm f σ p).val=projectiveLineGLMap (quarticTransport f)⁻¹
      (projectiveLineGaloisMap σ (projectiveLineGLMap (quarticTransport f) p.val)) := rfl

theorem quarticTransportPerm_locallyConstant {A B : K} (f : quarticInvariantFiber A B) :
    IsLocallyConstant (quarticTransportPerm f) := by
  let : Finite (f.val.map j).projectiveRoots :=
    ((f.val.map j).projectiveRoots_card ((f.val.map_nonsingular j).mpr f.property.2.2)).1
  let e := quarticTransportRoots f
  let encode (p : Equiv.Perm (f.val.map j).projectiveRoots) : Equiv.Perm (CanonicalQuarticRoots A B) :=
    e.trans (p.trans e.symm)
  exact fun S=>f.val.rootGaloisPerm_locallyConstant (encode ⁻¹' S)

def quarticTransportAction {A B : K} (f : quarticInvariantFiber A B) :
    FiniteGaloisAction K (Equiv.Perm (CanonicalQuarticRoots A B)) :=
  ⟨quarticTransportPerm f,quarticTransportPerm_locallyConstant f⟩

theorem quarticTransport_difference_class {A B : K} (hn : (trivialQuartic A B).nonsingular)
    (f h : quarticInvariantFiber A B) (he : quarticTransportPerm f=quarticTransportPerm h)
    (σ : GaloisAut K) :
    ProjGenLinGroup.mk ((quarticTransport f)⁻¹*GeneralLinearGroup.map σ.toRingHom (quarticTransport f))=
    ProjGenLinGroup.mk ((quarticTransport h)⁻¹*GeneralLinearGroup.map σ.toRingHom (quarticTransport h)) := by
  have hcanon : (trivialQuartic (j A) (j B)).nonsingular := by
    rw [← trivialQuartic_map j]
    exact (BinaryQuartic.map_nonsingular _ j).mpr hn
  apply projectiveLineGLMap_trivialQuartic_agree _ _ hcanon
  intro p hp
  have hp' : p∈CanonicalQuarticRoots A B := by change p∈((trivialQuartic A B).map j).projectiveRoots; rw [trivialQuartic_map]; exact hp
  let q := (trivialQuartic A B).rootGaloisEquiv σ⁻¹ ⟨p,hp'⟩
  have hq : projectiveLineGaloisMap σ q.val=p := by
    have hh := ((trivialQuartic A B).rootGaloisPerm.map_mul σ σ⁻¹)
    rw [mul_inv_cancel,map_one] at hh
    exact congrArg Subtype.val (congrArg (fun e : Equiv.Perm (CanonicalQuarticRoots A B)=>e ⟨p,hp'⟩) hh).symm
  have hd := congrArg Subtype.val (congrArg (fun e : GaloisAut K→* Equiv.Perm (CanonicalQuarticRoots A B)=>e σ q) he)
  rw [quarticTransportPerm_apply,quarticTransportPerm_apply,
    projectiveLineGaloisMap_GLMap,projectiveLineGaloisMap_GLMap,
    hq,← projectiveLineGLMap_mul,← projectiveLineGLMap_mul] at hd
  exact hd

theorem quarticTransport_transition_fixed {A B : K} (hn : (trivialQuartic A B).nonsingular)
    (f h : quarticInvariantFiber A B) (he : quarticTransportPerm f=quarticTransportPerm h) :
    projectiveLinearFixed (ProjGenLinGroup.mk (quarticTransport h*(quarticTransport f)⁻¹)) := by
  intro σ
  have hh := quarticTransport_difference_class hn f h he σ
  simp only [map_mul,map_inv,← ProjGenLinGroup.map_mk] at hh ⊢
  -- Multiplying the identical relative projectivities by the two
  -- transporters gives equality of the Galois-transformed transition.
  calc
    ProjGenLinGroup.map σ.toRingHom (ProjGenLinGroup.mk (quarticTransport h))*
      (ProjGenLinGroup.map σ.toRingHom (ProjGenLinGroup.mk (quarticTransport f)))⁻¹ =
      ProjGenLinGroup.mk (quarticTransport h)*
        ((ProjGenLinGroup.mk (quarticTransport h))⁻¹*
          ProjGenLinGroup.map σ.toRingHom (ProjGenLinGroup.mk (quarticTransport h)))*
        (ProjGenLinGroup.map σ.toRingHom (ProjGenLinGroup.mk (quarticTransport f)))⁻¹ := by group
    _ = ProjGenLinGroup.mk (quarticTransport h)*(ProjGenLinGroup.mk (quarticTransport f))⁻¹ := by
      rw [← hh]
      group

end SelmerRank
