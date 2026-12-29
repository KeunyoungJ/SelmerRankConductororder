import SelmerRank.HigherOrrPhase

/-! A pair of determinant-one automorphisms of the standard lattices
gives an integral element in the dual quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {m n k s : ℕ} {a b : ℤ}
    (h : ((m+1:ℕ):ℤ)*k*a+((n+1:ℕ):ℤ)*b=0)
local notation "H" => (fun v : InfinitePlace K => Ker (InfinitePlace.Completion v) (m+1) (n+1) k ⧸ Center (InfinitePlace.Completion v) h)
local notation "π" => (fun v : InfinitePlace K => MonoidHom.comp
  (QuotientGroup.mk' (Center (InfinitePlace.Completion v) h)) (dualKer (m+1) (n+1) k))

def orrRational (x : GL (Fin (m+1)) K) (y : GL (Fin (n+1)) K)
    (hx : GeneralLinearGroup.det x = 1) (hy : GeneralLinearGroup.det y = 1) :
    Ker K (m+1) (n+1) k ⧸ Center K h :=
  QuotientGroup.mk' (Center K h) (dualKer _ _ _ (make x y hx hy))

theorem orr_rational_four (x : GL (Fin 2) K) (y : GL (Fin 4) K)
    (hx : GeneralLinearGroup.det x = 1) (hy : GeneralLinearGroup.det y = 1)
    (h₁ : Arrow 1 1 x) (h₂ : Arrow 1 1 y) :
    WeilBeta.finite (QuadricWeilAdeles.δGroup K)
      (orrRational (m:=1) (n:=3) (k:=1) (a:= -2) (b:=1) (by decide) x y hx hy)
      ∈ QuadricWeilAdeles.quotientU K :=
  standard_four_finite (dualKer _ _ _ (make x y hx hy)) (dual_arrow _ h₁) (dual_arrow _ h₂)

theorem orr_rational_five (x y : GL (Fin 5) K)
    (hx : GeneralLinearGroup.det x = 1) (hy : GeneralLinearGroup.det y = 1)
    (h₁ : Arrow 1 1 x) (h₂ : Arrow 1 1 y) :
    WeilBeta.finite (PfaffianWeilAdeles.δGroup K)
      (orrRational (m:=4) (n:=4) (k:=2) (a:=1) (b:= -2) (by decide) x y hx hy)
      ∈ PfaffianWeilAdeles.quotientU K :=
  standard_five_finite (dualKer _ _ _ (make x y hx hy)) (dual_arrow _ h₁) (dual_arrow _ h₂)

theorem dual_gl_map {F E : Type} [Field F] [Field E] (φ : F →+* E) (g : GL (Fin n) F) :
    GeneralLinearGroup.map φ (dualGL n g) = dualGL n (GeneralLinearGroup.map φ g) := by
  apply Units.ext
  change ((g⁻¹).val.transpose).map φ = ((GeneralLinearGroup.map φ g)⁻¹).val.transpose
  rw [←map_inv]
  rfl

omit [NumberField K] in
theorem orr_rational_arch (x : GL (Fin (m+1)) K) (y : GL (Fin (n+1)) K)
    (hx : GeneralLinearGroup.det x = 1) (hy : GeneralLinearGroup.det y = 1)
    (v : InfinitePlace K) (p : GeneralLinearGroup.det (blockMap K m x v) = 1)
    (q : GeneralLinearGroup.det (blockMap K n y v) = 1) :
    matrixCentralQuotientMap _ _ _ _ _ h (algebraMap K v.Completion) (orrRational h x y hx hy) =
      π v (make _ _ p q) := by
  rw [orrRational,matrixCentralQuotientMap_mk]
  apply congrArg (QuotientGroup.mk' _)
  exact Subtype.ext (Prod.ext (dual_gl_map _ _) (dual_gl_map _ _))

end SelmerRank.HigherSiegel
