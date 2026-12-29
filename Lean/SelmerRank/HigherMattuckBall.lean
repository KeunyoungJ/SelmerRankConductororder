import SelmerRank.HigherMattuckValuation

/-! A nested-ball argument for sequences with geometrically shrinking
errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "w" => ValuationSubring.valuation (LocalIntegers v)

theorem formal_sequence_ball (r : ℕ → L) (hr : ∀ n, w (r n) ≤ 1)
    (hmono : ∀ n, w (r (n+1)) ≤ w (r n)) (x : ℕ → A)
    (hx : ∀ n, w ((x (n+1):L) - x n) ≤ w (r n)) :
    ∃ y : A, ∀ n, w ((y:L) - x n) ≤ w (r n) := by
  let S (n : ℕ) := {y : A | w ((y:L) - x n) ≤ w (r n)}
  have hs (n : ℕ) : S (n+1) ⊆ S n := by
    intro z hz
    change w ((z:L)-x (n+1)) ≤ w (r (n+1)) at hz
    change w ((z:L)-x n) ≤ w (r n)
    rw [show (z:L)-x n = ((z:L)-x (n+1))+((x (n+1):L)-x n) by ring]
    exact (w).map_add_le (hz.trans (hmono n)) (hx n)
  have hclosed (n : ℕ) : IsClosed (S n) := by
    exact formal_ball_translate v (r n) (hr n) (x n)
  have hn (n : ℕ) : (S n).Nonempty := ⟨x n,by simp [S]⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hs hn
    (hclosed 0).isCompact hclosed
  exact ⟨y,Set.mem_iInter.mp hy⟩

end SelmerRank.HigherRecord
