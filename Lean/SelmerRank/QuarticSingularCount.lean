import SelmerRank.QuarticSingularResidue
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [Fintype F]

def BinaryQuartic.tupleEquiv : BinaryQuartic F ≃ F × F × F × F × F where
  toFun f := (f.a₀,f.a₁,f.a₂,f.a₃,f.a₄)
  invFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
  left_inv f := by cases f; rfl
  right_inv t := by rcases t with ⟨a,b,c,d,e⟩; rfl

instance : Fintype (BinaryQuartic F) := Fintype.ofEquiv _ BinaryQuartic.tupleEquiv.symm

def BinaryQuartic.firstThree (f : BinaryQuartic F) : F × F × F :=
  (f.a₀,f.a₁,f.a₂)

omit [Field F] [Fintype F] in
theorem BinaryQuartic.eq_of_coeff_eq {f g : BinaryQuartic F}
    (h₀ : f.a₀=g.a₀) (h₁ : f.a₁=g.a₁) (h₂ : f.a₂=g.a₂)
    (h₃ : f.a₃=g.a₃) (h₄ : f.a₄=g.a₄) : f=g := by
  cases f
  cases g
  simp_all

variable (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)

include h₂ h₃ in
theorem quartic_singular_nonnull_count :
    (Finset.univ.filter fun f : BinaryQuartic F =>
      f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J ≠ 0).card ≤ 3*(Fintype.card F)^3 := by
  let S := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J ≠ 0
  have hcard := Finset.card_le_mul_card_image_of_maps_to (s:=S)
    (f:=BinaryQuartic.firstThree) (t:=Finset.univ) (fun f _ => Finset.mem_univ _) 3 (by
      intro t _
      let T := S.filter fun f => f.firstThree = t
      by_cases he : T.Nonempty
      · obtain ⟨f₀,hf₀⟩ := he
        have haux (f : BinaryQuartic F) (hf : f ∈ T) :
            f.a₀ = f₀.a₀ ∧ f.a₁ = f₀.a₁ ∧ f.a₂ = f₀.a₂ ∧ f.a₃ = f₀.a₃ := by
          have ht := (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hf₀).2.symm
          have ha := congrArg Prod.fst ht
          have hb := congrArg (fun t => t.2.1) ht
          have hc := congrArg (fun t => t.2.2) ht
          change f.a₀=f₀.a₀ at ha
          change f.a₁=f₀.a₁ at hb
          change f.a₂=f₀.a₂ at hc
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hs₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
          have h₈ : (8:F) ≠ 0 := by rw [show (8:F)=2^3 by ring]; exact pow_ne_zero _ h₂
          refine ⟨ha,hb,hc,mul_left_cancel₀ (mul_ne_zero h₈ (pow_ne_zero 2 hs₀.2.1)) ?_⟩
          have h := f.singular_J_ne_zero_relation h₂ h₃ hs.1 hs.2.2
          rw [ha,hb,hc] at h
          rw [h,f₀.singular_J_ne_zero_relation h₂ h₃ hs₀.1 hs₀.2.2]
        let P := quarticLastDisc f₀.a₀ f₀.a₁ f₀.a₂ f₀.a₃
        have hP : P ≠ 0 := quarticLastDisc_ne_zero h₂ h₃ _ _ _ _
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1)
        calc
          T.card ≤ P.roots.toFinset.card := by
            apply Finset.card_le_card_of_injOn BinaryQuartic.a₄
            · intro f hf
              change f.a₄ ∈ P.roots.toFinset
              rw [Multiset.mem_toFinset,Polynomial.mem_roots hP]
              obtain ⟨ha,hb,hc,hd⟩ := haux f hf
              change P.eval f.a₄ = 0
              dsimp [P]
              rw [← ha,← hb,← hc,← hd]
              exact (quarticLastDisc_eval f).trans
                ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1.1)
            · intro f hf g hg hfg
              obtain ⟨ha,hb,hc,hd⟩ := haux f hf
              obtain ⟨ha',hb',hc',hd'⟩ := haux g hg
              exact BinaryQuartic.eq_of_coeff_eq (ha.trans ha'.symm) (hb.trans hb'.symm)
                (hc.trans hc'.symm) (hd.trans hd'.symm) hfg
          _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
          _ ≤ 3 := quarticLastDisc_degree_le _ _ _ _
      · simp [T,Finset.not_nonempty_iff_eq_empty.mp he])
  change S.card ≤ 3*Fintype.card F^3
  simpa [Fintype.card_prod,pow_succ,pow_two,Nat.mul_assoc] using hcard

include h₂ h₃ in
theorem quartic_singular_null_count :
    (Finset.univ.filter fun f : BinaryQuartic F =>
      f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J = 0).card ≤ 2*(Fintype.card F)^3 := by
  let S := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J = 0
  have hcard := Finset.card_le_mul_card_image_of_maps_to (s:=S)
    (f:=BinaryQuartic.firstThree) (t:=Finset.univ) (fun f _ => Finset.mem_univ _) 2 (by
      intro t _
      let T := S.filter fun f => f.firstThree = t
      by_cases he : T.Nonempty
      · obtain ⟨f₀,hf₀⟩ := he
        have haux (f : BinaryQuartic F) (hf : f ∈ T) :
            f.a₀=f₀.a₀ ∧ f.a₁=f₀.a₁ ∧ f.a₂=f₀.a₂ := by
          have ht := (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hf₀).2.symm
          exact ⟨congrArg Prod.fst ht,congrArg (fun t => t.2.1) ht,congrArg (fun t => t.2.2) ht⟩
        have hI (f : BinaryQuartic F) (hf : f ∈ T) : f.I=0 := by
          have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          exact f.I_eq_zero_of_disc_J h₂ hh.1.1 hh.2.2
        let P := quarticNullPolynomial f₀.a₀ f₀.a₁ f₀.a₂
        have ha₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2.2.1
        have hP : P ≠ 0 := quarticNullPolynomial_ne_zero h₂ h₃ _ _ _ ha₀
        calc
          T.card ≤ P.roots.toFinset.card := by
            apply Finset.card_le_card_of_injOn BinaryQuartic.a₃
            · intro f hf
              change f.a₃ ∈ P.roots.toFinset
              rw [Multiset.mem_toFinset,Polynomial.mem_roots hP]
              obtain ⟨ha,hb,hc⟩ := haux f hf
              change P.eval f.a₃ = 0
              dsimp [P]
              rw [← ha,← hb,← hc,quarticNullPolynomial_eval,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2,hI f hf]
              ring
            · intro f hf g hg hfg
              obtain ⟨ha,hb,hc⟩ := haux f hf
              obtain ⟨ha',hb',hc'⟩ := haux g hg
              have h12 : (12:F) ≠ 0 := by
                rw [show (12:F)=2^2*3 by ring]
                exact mul_ne_zero (pow_ne_zero _ h₂) h₃
              have he₄ : f.a₄=g.a₄ := by
                apply mul_left_cancel₀ (mul_ne_zero h12 ha₀)
                have hfI := hI f hf
                have hgI := hI g hg
                unfold BinaryQuartic.I at hfI hgI
                rw [ha,hb,hc,hfg] at hfI
                rw [ha',hb',hc'] at hgI
                linear_combination hfI-hgI
              exact BinaryQuartic.eq_of_coeff_eq (ha.trans ha'.symm) (hb.trans hb'.symm)
                (hc.trans hc'.symm) hfg he₄
          _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
          _ ≤ 2 := quarticNullPolynomial_degree_le _ _ _
      · simp [T,Finset.not_nonempty_iff_eq_empty.mp he])
  change S.card ≤ 2*Fintype.card F^3
  simpa [Fintype.card_prod,pow_succ,pow_two,Nat.mul_assoc] using hcard

include h₂ h₃ in
theorem quartic_singular_linear_count :
    (Finset.univ.filter fun f : BinaryQuartic F =>
      f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ ≠ 0).card ≤ (Fintype.card F)^3 := by
  let S := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ ≠ 0
  have h27 : (27:F) ≠ 0 := by rw [show (27:F)=3^3 by ring]; exact pow_ne_zero _ h₃
  have h := Finset.card_le_card_of_injOn (s:=S) (t:=(Finset.univ : Finset (F×F×F)))
    (fun f => (f.a₁,f.a₂,f.a₃)) (fun _ _ => Finset.mem_univ _) (by
      intro f hf g hg he
      have hf' := (Finset.mem_filter.mp hf).2
      have hg' := (Finset.mem_filter.mp hg).2
      have ha := hf'.2.1.trans hg'.2.1.symm
      have hb := congrArg Prod.fst he
      have hc := congrArg (fun t => t.2.1) he
      have hd := congrArg (fun t => t.2.2) he
      change f.a₁=g.a₁ at hb
      change f.a₂=g.a₂ at hc
      change f.a₃=g.a₃ at hd
      have hfJ := (f.singular_a0_zero_a1_ne_zero h₂ h₃ hf'.1 hf'.2.1 hf'.2.2).2
      have hgJ := (g.singular_a0_zero_a1_ne_zero h₂ h₃ hg'.1 hg'.2.1 hg'.2.2).2
      have he₄ : f.a₄=g.a₄ := by
        apply mul_left_cancel₀ (mul_ne_zero h27 (pow_ne_zero 2 hg'.2.2))
        unfold BinaryQuartic.J at hfJ hgJ
        rw [hf'.2.1,hb,hc,hd] at hfJ
        rw [hg'.2.1] at hgJ
        linear_combination -hfJ+hgJ
      exact BinaryQuartic.eq_of_coeff_eq ha hb hc hd he₄)
  change S.card ≤ Fintype.card F^3
  simpa [Fintype.card_prod,pow_succ,pow_two,Nat.mul_assoc] using h

theorem quartic_singular_two_zero_count :
    (Finset.univ.filter fun f : BinaryQuartic F =>
      f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ = 0).card ≤ (Fintype.card F)^3 := by
  let S := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ = 0
  have h := Finset.card_le_card_of_injOn (s:=S) (t:=(Finset.univ : Finset (F×F×F)))
    (fun f => (f.a₂,f.a₃,f.a₄)) (fun _ _ => Finset.mem_univ _) (by
      intro f hf g hg he
      have hf' := (Finset.mem_filter.mp hf).2
      have hg' := (Finset.mem_filter.mp hg).2
      exact BinaryQuartic.eq_of_coeff_eq (hf'.2.1.trans hg'.2.1.symm)
        (hf'.2.2.trans hg'.2.2.symm)
        (congrArg Prod.fst he) (congrArg (fun t => t.2.1) he) (congrArg (fun t => t.2.2) he))
  change S.card ≤ Fintype.card F^3
  simpa [Fintype.card_prod,pow_succ,pow_two,Nat.mul_assoc] using h

include h₂ h₃ in
/-- Actual codimension-two count for the binary-quartic discriminant
singular locus over every finite field of characteristic different from 2,3. -/
theorem quartic_singular_count :
    (Finset.univ.filter fun f : BinaryQuartic F => f.IsSingularDiscriminant).card ≤
      7*(Fintype.card F)^3 := by
  let S := Finset.univ.filter fun f : BinaryQuartic F => f.IsSingularDiscriminant
  let S₁ := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J ≠ 0
  let S₂ := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ ≠ 0 ∧ f.J = 0
  let S₃ := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ ≠ 0
  let S₄ := Finset.univ.filter fun f : BinaryQuartic F =>
    f.IsSingularDiscriminant ∧ f.a₀ = 0 ∧ f.a₁ = 0
  have he : S = ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    ext f
    simp only [S,S₁,S₂,S₃,S₄,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    by_cases ha : f.a₀=0 <;> by_cases hb : f.a₁=0 <;> by_cases hJ : f.J=0 <;> simp [ha,hb,hJ]
  change S.card ≤ _
  rw [he]
  have hcard := Finset.card_union_le ((S₁ ∪ S₂) ∪ S₃) S₄
  have hcard' := Finset.card_union_le (S₁ ∪ S₂) S₃
  have hcard'' := Finset.card_union_le S₁ S₂
  have h₁ := quartic_singular_nonnull_count (F:=F) h₂ h₃
  have h₂' := quartic_singular_null_count (F:=F) h₂ h₃
  have h₃' := quartic_singular_linear_count (F:=F) h₂ h₃
  have h₄ := quartic_singular_two_zero_count (F:=F)
  change S₁.card ≤ _ at h₁
  change S₂.card ≤ _ at h₂'
  change S₃.card ≤ _ at h₃'
  change S₄.card ≤ _ at h₄
  omega

end SelmerRank
