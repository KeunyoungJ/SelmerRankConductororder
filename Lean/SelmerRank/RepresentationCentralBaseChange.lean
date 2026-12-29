import SelmerRank.RepresentationCentralQuotient
import SelmerRank.QuadraticCharacterClasses

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank

variable {F E : Type} [Field F] [Field E]

def matrixPairMap (a b : ℕ) (φ : F →+* E) :
    (GL (Fin a) F × GL (Fin b) F) →* (GL (Fin a) E × GL (Fin b) E) :=
  (GeneralLinearGroup.map φ).prodMap (GeneralLinearGroup.map φ)

theorem matrixDetPair_map (a b k : ℕ) (φ : F →+* E)
    (g : GL (Fin a) F × GL (Fin b) F) :
    matrixDetPair a b k (matrixPairMap a b φ g)=Units.map φ (matrixDetPair a b k g) := by
  simp [matrixPairMap,matrixDetPair,GeneralLinearGroup.map_det,map_mul,map_pow]

def matrixDetKernelMap (a b k : ℕ) (φ : F →+* E) :
    (matrixDetPair (F:=F) a b k).ker →* (matrixDetPair (F:=E) a b k).ker :=
  ((matrixPairMap a b φ).comp (matrixDetPair (F:=F) a b k).ker.subtype).codRestrict _ (fun g => by
    change matrixDetPair a b k (matrixPairMap a b φ g.val)=1
    rw [matrixDetPair_map,show matrixDetPair a b k g.val=1 from g.property,map_one])

theorem matrixDetKernelMap_apply (a b k : ℕ) (φ : F →+* E)
    (g : (matrixDetPair (F:=F) a b k).ker) :
    (matrixDetKernelMap a b k φ g).val=matrixPairMap a b φ g.val := rfl

theorem matrixCentralTorus_map (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (φ : F →+* E) (u : Fˣ) :
    matrixDetKernelMap a b k φ (matrixCentralTorus a b k r s hdet u)=
      matrixCentralTorus a b k r s hdet (Units.map φ u) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [matrixDetKernelMap_apply,matrixPairMap,matrixCentralTorus,matrixScalarPair,
    GeneralLinearGroup.map_scalar,map_zpow]

def matrixCentralQuotientMap (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (φ : F →+* E) :
    matrixCentralQuotient (F:=F) a b k r s hdet →*
      matrixCentralQuotient (F:=E) a b k r s hdet :=
  QuotientGroup.map _ _ (matrixDetKernelMap a b k φ) (by
    rintro _ ⟨u,rfl⟩
    change matrixDetKernelMap a b k φ (matrixCentralTorus a b k r s hdet u) ∈
      (matrixCentralTorus (F:=E) a b k r s hdet).range
    rw [matrixCentralTorus_map]
    exact ⟨_,rfl⟩)

theorem matrixCentralQuotientMap_mk (a b k : ℕ) (r s : ℤ)
    (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0) (φ : F →+* E)
    (g : (matrixDetPair (F:=F) a b k).ker) :
    matrixCentralQuotientMap a b k r s hdet φ (QuotientGroup.mk' _ g)=
      QuotientGroup.mk' _ (matrixDetKernelMap a b k φ g) := rfl

theorem generalLinear_map_injective {n : Type} [Fintype n] [DecidableEq n]
    (φ : F →+* E) : Function.Injective (GeneralLinearGroup.map (n:=n) φ) := by
  intro g h he
  apply Units.ext
  ext i j
  exact φ.injective (by simpa only [GeneralLinearGroup.map_apply] using
    (congrArg (fun g' : GL n E => g' i j) he))

theorem matrixDetKernelMap_injective (a b k : ℕ) (φ : F →+* E) :
    Function.Injective (matrixDetKernelMap a b k φ) := by
  intro g h he
  apply Subtype.ext
  apply Prod.ext
  · exact generalLinear_map_injective φ (congrArg (fun x : (matrixDetPair (F:=E) a b k).ker=>x.val.1) he)
  · exact generalLinear_map_injective φ (congrArg (fun x : (matrixDetPair (F:=E) a b k).ker=>x.val.2) he)

theorem generalLinear_exists_nonzero_entry {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (g : GL n F) :
    ∃ i j : n, g i j≠0 := by
  by_contra! h
  have he : (g:Matrix n n F)=0 := by ext i j; exact h i j
  have hn : (GeneralLinearGroup.det g:F)≠0 := Units.ne_zero _
  rw [GeneralLinearGroup.val_det_apply,he,Matrix.det_zero] at hn
  exact hn rfl

end SelmerRank
