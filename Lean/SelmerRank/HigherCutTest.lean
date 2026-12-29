import SelmerRank.HigherArchLabel

/-! Pass the actual joint test on the archimedean invariant and
the finite label to the retained weighted orbit bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)

def cut (p : (Fin (n+1) → K) → Fin 2 → K)
    (f : Labels K (n+1) c → ArchPair K → ℝ) (l : Labels K (n+1) c) (y : Fin (n+1) → K) :=
  if h : regular (p y) then f l (archPairOf ⟨(p y 0,p y 1),h⟩) else 0

theorem cut_eq (p : (Fin (n+1) → K) → Fin 2 → K)
    (f : Labels K (n+1) c → ArchPair K → ℝ) (l : Labels K (n+1) c) (y : Fin (n+1) → K)
    (a : Pair K) (h : p y 0 = a.val.1 ∧ p y 1 = a.val.2) :
    cut c p f l y = f l (archPairOf a) := by
  have hr : regular (p y) := by rw [regular,h.1,h.2]; exact a.property
  rw [cut,dite_eq_left hr,show (⟨(p y 0,p y 1),hr⟩ : Pair K) = a from Subtype.ext (Prod.ext h.1 h.2)]

theorem cut_range (p : (Fin (n+1) → K) → Fin 2 → K)
    (f : Labels K (n+1) c → ArchPair K → ℝ)
    (hf : ∀ l y, 0 ≤ f l y ∧ f l y ≤ 1)
    (l : Labels K (n+1) c) (y : Fin (n+1) → K) :
    0 ≤ cut c p f l y ∧ cut c p f l y ≤ 1 := by
  unfold cut
  split
  · exact hf _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem cut_exact (p : (Fin (n+1) → K) → Fin 2 → K)
    (f : Labels K (n+1) c → ArchPair K → ℝ)
    (y : Fin (n+1) → K) (a : Pair K) (h : p y 0 = a.val.1 ∧ p y 1 = a.val.2)
    (x : AdelicVectors K (n+1)) (hf : f (labels D c x (S ∪ D.activePrimes S x)) (archPairOf a) = 1) :
    archTest D S c (cut c p f) y x (D.activePrimes S x) = 1 := by
  rw [archTest,cut_eq c p f _ y a h]
  exact hf

end SelmerRank.HigherRecord
