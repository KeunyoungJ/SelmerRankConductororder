import SelmerRank.QuarticBodyRawPairMain
import SelmerRank.QuarticHaarConstant
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open QuarticPGLChart QuarticArchChart
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticWeilGroup (K : Type) [Field K] [NumberField K] :=
  QuarticFiniteAdeles K × QuarticArchGroup K

def quarticWeilDiagonal : (PGL(Fin 2,K))ᵐᵒᵖ →* QuarticWeilGroup K :=
  quarticAdelicDiagonal.prod quarticRationalArchMap

/-- The groups are opposites. Left translation by the rational diagonal
therefore realizes the right quotient G(A)/G(K) used by Weil. -/
def quarticWeilRepresentativeSet (D : Set (QuarticWeilGroup K)) : Prop :=
  ∀ z : QuarticWeilGroup K, ∃! g : (PGL(Fin 2,K))ᵐᵒᵖ, quarticWeilDiagonal g * z ∈ D

def quarticWeilFiniteSlice (q : QuarticAdelicClass K) : Set (QuarticFiniteAdeles K) :=
  (fun y => quarticAdelicNormalizedBeta q * y) ⁻¹' (quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K))

theorem quarticWeilFiniteSlice_cover (y : QuarticFiniteAdeles K) :
    ∃ q : QuarticAdelicClass K, ∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,
      quarticAdelicDiagonal g * y ∈ quarticWeilFiniteSlice q := by
  obtain ⟨q,u,g,hg⟩ := quarticAdelicNormalizedBeta_cover y⁻¹
  refine ⟨q,g,?_⟩
  change quarticAdelicNormalizedBeta q * (quarticAdelicDiagonal g * y) ∈ quarticAdelicU
  rw [show quarticAdelicNormalizedBeta q * (quarticAdelicDiagonal g * y) = u.val⁻¹ by
    calc
      _ = u.val⁻¹ * (u.val * quarticAdelicNormalizedBeta q * quarticAdelicDiagonal g) * y := by group
      _ = _ := by rw [←hg]; group]
  exact quarticAdelicU.inv_mem u.property

theorem quarticWeilFiniteSlice_unique (y : QuarticFiniteAdeles K)
    {q r : QuarticAdelicClass K} {g h : (PGL(Fin 2,K))ᵐᵒᵖ}
    (hg : quarticAdelicDiagonal g * y ∈ quarticWeilFiniteSlice q)
    (hh : quarticAdelicDiagonal h * y ∈ quarticWeilFiniteSlice r) :
    q = r ∧ h*g⁻¹ ∈ quarticBetaGroup q := by
  let a := quarticAdelicNormalizedBeta q
  let b := quarticAdelicNormalizedBeta r
  let φ := quarticAdelicDiagonal (K:=K)
  have hu : b*φ h* (φ g)⁻¹*a⁻¹ ∈ quarticAdelicU := by
    rw [show b*φ h*(φ g)⁻¹*a⁻¹ = (b*(φ h*y))*(a*(φ g*y))⁻¹ by group]
    exact quarticAdelicU.mul_mem hh (quarticAdelicU.inv_mem hg)
  have hqr : q = r := by
    refine quarticAdelicNormalizedBeta_unique q r ⟨⟨_,hu⟩,g*h⁻¹,?_⟩
    change b = b*φ h*(φ g)⁻¹*a⁻¹*a*φ (g*h⁻¹)
    rw [map_mul,map_inv]
    group
  refine ⟨hqr,?_⟩
  change a*φ (h*g⁻¹)*a⁻¹ ∈ quarticAdelicU
  rw [map_mul,map_inv,←mul_assoc]
  rwa [show b=a by rw [show b=quarticAdelicNormalizedBeta r from rfl,←hqr]] at hu

theorem quarticWeilFiniteSlice_mul {q : QuarticAdelicClass K} {y : QuarticFiniteAdeles K}
    (hy : y ∈ quarticWeilFiniteSlice q) {g : (PGL(Fin 2,K))ᵐᵒᵖ} (hg : g ∈ quarticBetaGroup q) :
    quarticAdelicDiagonal g * y ∈ quarticWeilFiniteSlice q := by
  let a := quarticAdelicNormalizedBeta q
  change a*(quarticAdelicDiagonal g*y) ∈ quarticAdelicU
  rw [show a*(quarticAdelicDiagonal g*y) = (a*quarticAdelicDiagonal g*a⁻¹)*(a*y) by group]
  exact quarticAdelicU.mul_mem hg hy

def quarticWeilDomain (F : QuarticAdelicClass K → Set (QuarticArchGroup K)) :
    Set (QuarticWeilGroup K) := ⋃ q, quarticWeilFiniteSlice q ×ˢ F q

theorem quarticWeilDomain_exact (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
    (hF : ∀ q x, ∃! t : quarticBetaArchGroup q, t.val * x ∈ F q) :
    quarticWeilRepresentativeSet (quarticWeilDomain F) := by
  rintro ⟨y,x⟩
  obtain ⟨q,g,hg⟩ := quarticWeilFiniteSlice_cover y
  obtain ⟨t,ht,huniq⟩ := hF q (quarticRationalArchMap g*x)
  obtain ⟨a,ha,he⟩ := t.property
  refine ⟨a*g,mem_iUnion.mpr ⟨q,?_⟩,?_⟩
  · change quarticAdelicDiagonal (a*g)*y ∈ quarticWeilFiniteSlice q ∧
      quarticRationalArchMap (a*g)*x ∈ F q
    rw [map_mul,map_mul,mul_assoc,mul_assoc,he]
    exact ⟨quarticWeilFiniteSlice_mul hg ha,ht⟩
  · intro b hb
    obtain ⟨r,hr⟩ := mem_iUnion.mp hb
    change quarticAdelicDiagonal b*y ∈ quarticWeilFiniteSlice r ∧
      quarticRationalArchMap b*x ∈ F r at hr
    obtain ⟨hqr,hb'⟩ := quarticWeilFiniteSlice_unique y hg hr.1
    subst r
    let u : quarticBetaArchGroup q := ⟨quarticRationalArchMap (b*g⁻¹),_,hb',rfl⟩
    have hu : u.val*(quarticRationalArchMap g*x) ∈ F q := by
      rw [show u.val=quarticRationalArchMap (b*g⁻¹) from rfl,map_mul,map_inv]
      simpa only [mul_assoc,inv_mul_cancel_left] using hr.2
    have hu' : b*g⁻¹ = a := quarticRationalArchMap_injective
      ((congrArg Subtype.val (huniq u hu)).trans he.symm)
    rw [←hu',inv_mul_cancel_right]

end SelmerRank.QuarticPoint
