import SelmerRank.IntegralOrbitFibers
import SelmerRank.OrbitAveraging

/-! Algebraic orbit decomposition for the finite adelic double-coset
representatives. The data specify the actual group map, integral
predicate and class representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MulAction
open scoped Classical

namespace SelmerRank
variable {G L X V : Type} [Group G] [Group L] [MulAction G X] [MulAction L V]
variable (φ : G→*L) (U : Subgroup L) (f : X) (j : X→V)
variable (P : V→Prop)
variable (hP : ∀ u∈U,∀ x, P (u • x) ↔ P x)
variable (hj : ∀ g x,j (g • x)=φ g • j x)

def betaSubgroup (β : L) : Subgroup G where
  carrier := {g | β*φ g*β⁻¹ ∈ U}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change β*φ (a*b)*β⁻¹ ∈ U
    rw [map_mul,show β*(φ a*φ b)*β⁻¹=(β*φ a*β⁻¹)*(β*φ b*β⁻¹) by group]
    exact U.mul_mem ha hb
  inv_mem' {a} ha := by
    change β*φ a⁻¹*β⁻¹ ∈ U
    rw [map_inv,show β*(φ a)⁻¹*β⁻¹=(β*φ a*β⁻¹)⁻¹ by group]
    exact U.inv_mem ha

abbrev AdmissibleElement := {l : L // P (l • j f)}

def adelicDoubleRel : Setoid (AdmissibleElement (L:=L) f j P) where
  r l l' := ∃ u : U, ∃ t : stabilizer G f, l'.val=(u:L)*l.val*φ t.val
  iseqv := by
    constructor
    · intro l
      exact ⟨1,1,by simp⟩
    · rintro l l' ⟨u,t,h⟩
      refine ⟨u⁻¹,t⁻¹,?_⟩
      change l.val=u.val⁻¹*l'.val*φ (t.val⁻¹)
      rw [h,map_inv]
      group
    · rintro l l' l'' ⟨u,t,h⟩ ⟨u',t',h'⟩
      refine ⟨u'*u,t*t',?_⟩
      change l''.val=(u'.val*u.val)*l.val*φ (t.val*t'.val)
      rw [h',h,map_mul]
      group

abbrev AdelicDoubleQuotient := Quotient (adelicDoubleRel φ U f j P)

variable {ι : Type} (β : ι→L)
variable (cover : ∀ l : L, ∃ i : ι, ∃ u : U, ∃ g : G, l=(u:L)*β i*φ g)
variable (unique : ∀ i i' : ι, (∃ u : U, ∃ g : G, β i'=(u:L)*β i*φ g) → i=i')

def betaMap (i : ι)
    (q : IntegralOrbitQuotient (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x))) :
    AdelicDoubleQuotient φ U f j P := by
  let r := integralOrbitRepresentative (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x)) q
  refine Quotient.mk _ ⟨β i*φ r,?_⟩
  rw [mul_smul,←hj,integralOrbitRepresentative_spec]
  exact q.out.property.2

include cover unique hP hj in
/-- The disjoint union of the rational integral orbit quotients for
the specified double coset representatives is precisely the double
quotient of all admissible local transformations. -/
theorem betaMap_bijective :
    Function.Bijective (fun q : Σ i : ι,
      IntegralOrbitQuotient (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x)) =>
      betaMap φ U f j P hj β q.1 q.2) := by
  constructor
  · rintro ⟨i,q⟩ ⟨i',q'⟩ he
    let a := integralOrbitRepresentative (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x)) q
    let b := integralOrbitRepresentative (betaSubgroup φ U (β i')) f (fun x=>P (β i' • j x)) q'
    obtain ⟨u,t,hh⟩ := Quotient.exact he
    change β i'*φ b=(u:L)*(β i*φ a)*φ t.val at hh
    have hei : i=i' := unique i i' ⟨u,a*t.val*b⁻¹,by
      rw [map_mul,map_mul,map_inv]
      calc
        _ = (β i'*φ b)*(φ b)⁻¹ := by group
        _ = _ := by rw [hh]; group⟩
    subst i'
    apply congrArg (Sigma.mk i)
    let z := b*t.val⁻¹*a⁻¹
    have hz : z ∈ betaSubgroup φ U (β i) := by
      change β i*φ z*(β i)⁻¹∈U
      have heq : β i*φ z*(β i)⁻¹=(u:L) := by
        dsimp [z]
        rw [map_mul,map_mul,map_inv,map_inv]
        calc
          _ = (β i*φ b)*(φ t.val)⁻¹*(φ a)⁻¹*(β i)⁻¹ := by group
          _ = _ := by rw [hh]; group
      rw [heq]
      exact u.property
    rw [←Quotient.out_eq q,←Quotient.out_eq q']
    apply Quotient.sound
    apply MulAction.mem_orbit_symm.mp
    refine ⟨⟨z,hz⟩,?_⟩
    change z • q.out.val=q'.out.val
    have ha : a • f=q.out.val := integralOrbitRepresentative_spec _ _ _ _
    have hb : b • f=q'.out.val := integralOrbitRepresentative_spec _ _ _ _
    have ht : t.val⁻¹ • f=f := (t⁻¹ : stabilizer G f).property
    rw [←ha,←hb,←mul_smul]
    have heq : z*a=b*t.val⁻¹ := by dsimp [z]; group
    rw [heq,mul_smul,ht]
  · intro q
    obtain ⟨i,u,g,hg⟩ := cover q.out.val
    let x : IntegralOrbitPoint (G:=G) f (fun x=>P (β i • j x)) :=
      ⟨g • f,⟨⟨g,rfl⟩,by
        have he := q.out.property
        rw [hg,mul_smul,mul_smul,hP u.val u.property,←hj] at he
        exact he⟩⟩
    let q₀ : IntegralOrbitQuotient (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x)) :=
      Quotient.mk _ x
    let a := integralOrbitRepresentative (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x)) q₀
    have he := Quotient.exact (Quotient.out_eq q₀)
    change q₀.out.val ∈ orbit (betaSubgroup φ U (β i)) x.val at he
    obtain ⟨v,hv⟩ := he
    have ha : a • f=v.val • (g • f) := (integralOrbitRepresentative_spec _ _ _ q₀).trans hv.symm
    let t : stabilizer G f := ⟨a⁻¹*v.val*g,by
      change (a⁻¹*v.val*g) • f=f
      rw [mul_assoc,mul_smul,mul_smul,←ha,inv_smul_smul]⟩
    let u' : U := ⟨u.val*(β i*φ v.val*(β i)⁻¹)⁻¹,U.mul_mem u.property (U.inv_mem v.property)⟩
    refine ⟨⟨i,q₀⟩,?_⟩
    rw [←Quotient.out_eq q]
    apply Quotient.sound
    refine ⟨u',t,?_⟩
    change q.out.val=u'.val*(β i*φ a)*φ t.val
    rw [hg]
    dsimp [u',t]
    rw [map_mul,map_mul,map_inv]
    group

end SelmerRank
