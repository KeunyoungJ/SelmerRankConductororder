import SelmerRank.QuarticInvariants
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.GetD

set_option autoImplicit false
open scoped BigOperators

namespace SelmerRank

/-- Integral coordinates of weights in the simple-root basis. All
coordinates are multiplied by the same positive denominator. -/
def standardWeight (scale n : ℕ) (indices : List ℕ) : List ℤ :=
  (List.range (n-1)).map fun j =>
    (scale:ℤ)*(indices.filter (fun i => decide (j+1 < i))).length -
      (indices.length:ℤ)*((scale/n:ℕ):ℤ)*(n-(j+1):ℕ)

def weightLe (x y : List ℤ) : Bool := (List.zipWith (fun a b => decide (a≤b)) x y).all id
def addWeight (x y : List ℤ) : List ℤ := List.zipWith (·+·) x y

structure CuspData where
  weights : List (List ℤ)
  roots : List (List ℤ)
  simple : List ℕ
  forbidden : List (Finset ℕ)
  maxima : List (Finset ℕ)

def CuspData.coords (D : CuspData) : Finset ℕ := Finset.range D.weights.length

def CuspData.lower (D : CuspData) (i : ℕ) : Finset ℕ :=
  D.coords.filter fun j => weightLe (D.weights.getD j []) (D.weights.getD i []) = true

def CuspData.upper (D : CuspData) (i : ℕ) : Finset ℕ :=
  D.coords.filter fun j => i ∈ D.coords ∧ weightLe (D.weights.getD i []) (D.weights.getD j []) = true

def CuspData.DownClosed (D : CuspData) (U : Finset ℕ) : Prop :=
  U ⊆ D.coords ∧ ∀ i ∈ U, D.lower i ⊆ U

inductive CuspCertificate where
  | bad
  | covered
  | empty
  | split (i : ℕ) (yes no : CuspCertificate)
  deriving DecidableEq

def CuspCertificate.check (D : CuspData) (lo hi : Finset ℕ) : CuspCertificate → Bool
  | .bad => D.forbidden.any (fun b => decide (b ⊆ lo))
  | .covered => D.maxima.any (fun s => decide (hi ⊆ s))
  | .empty => decide (¬ lo ⊆ hi)
  | .split i yes no =>
      yes.check D (lo ∪ D.lower i) hi && no.check D lo (hi \ D.upper i)

theorem CuspCertificate.sound (D : CuspData) (U : Finset ℕ)
    (hU : D.DownClosed U) (hgood : ∀ b ∈ D.forbidden, ¬ b ⊆ U)
    (C : CuspCertificate) (lo hi : Finset ℕ) (hlo : lo ⊆ U) (hhi : U ⊆ hi)
    (hcheck : C.check D lo hi = true) : ∃ s ∈ D.maxima, U ⊆ s := by
  induction C generalizing lo hi with
  | bad =>
    simp only [CuspCertificate.check,List.any_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨b,hb,hbl⟩ := hcheck
    exact False.elim (hgood b hb (hbl.trans hlo))
  | covered =>
    simp only [CuspCertificate.check,List.any_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨s,hs,hsh⟩ := hcheck
    exact ⟨s,hs,hhi.trans hsh⟩
  | empty =>
    simp only [CuspCertificate.check,decide_eq_true_eq] at hcheck
    exact False.elim (hcheck (hlo.trans hhi))
  | split i yes no ihy ihn =>
    simp only [CuspCertificate.check,Bool.and_eq_true] at hcheck
    by_cases hi' : i ∈ U
    · exact ihy _ _ (Finset.union_subset hlo (hU.2 i hi')) hhi hcheck.1
    · apply ihn lo (hi \ D.upper i) hlo _ hcheck.2
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨hhi hj,fun hj' => hi' ?_⟩
      apply hU.2 j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj').2.1, (Finset.mem_filter.mp hj').2.2⟩

end SelmerRank
