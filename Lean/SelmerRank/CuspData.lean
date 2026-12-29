import SelmerRank.CuspCertificates
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace SelmerRank

/-- Level 3, in the coordinate order of H's weight table. -/
def cuspData3 : CuspData where
  weights := [standardWeight 3 3 [1,1,1],
    standardWeight 3 3 [1,1,2],
    standardWeight 3 3 [1,1,3],
    standardWeight 3 3 [1,2,2],
    standardWeight 3 3 [1,2,3],
    standardWeight 3 3 [1,3,3],
    standardWeight 3 3 [2,2,2],
    standardWeight 3 3 [2,2,3],
    standardWeight 3 3 [2,3,3],
    standardWeight 3 3 [3,3,3]]
  roots := [[3,0],[3,3],[0,3]]
  simple := [0,2]
  forbidden := [{0, 1, 2}, {0, 1, 3}]
  maxima := [{0, 1}]

def cuspCert3 : CuspCertificate := (.split 0 (.split 1 (.split 8 .bad (.split 3 .bad (.split 2 .bad .covered))) .covered) .covered)

theorem cuspCover3 (U : Finset ℕ) (hd : cuspData3.DownClosed U)
    (h : ∀ b ∈ cuspData3.forbidden, ¬ b ⊆ U) : ∃ s ∈ cuspData3.maxima, U ⊆ s :=
  cuspCert3.sound cuspData3 U hd h ∅ cuspData3.coords (Finset.empty_subset _) hd.1 (by decide)

theorem cuspWeights3_check : cuspData3.weights = [[-6,-3],[-3,-3],[-3,0],[0,-3],[0,0],[0,3],[3,-3],[3,0],[3,3],[3,6]] := by decide

/-- Level 4, in the coordinate order of H's weight table. -/
def cuspData4 : CuspData where
  weights := [standardWeight 4 2 [1] ++ standardWeight 4 4 [1,1],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [1,2],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [1,3],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [1,4],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [2,2],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [2,3],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [2,4],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [3,3],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [3,4],
    standardWeight 4 2 [1] ++ standardWeight 4 4 [4,4],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [1,1],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [1,2],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [1,3],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [1,4],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [2,2],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [2,3],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [2,4],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [3,3],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [3,4],
    standardWeight 4 2 [2] ++ standardWeight 4 4 [4,4]]
  roots := [[4,0,0,0],[0,4,0,0],[0,4,4,0],[0,4,4,4],[0,0,4,0],[0,0,4,4],[0,0,0,4]]
  simple := [1,4,6,0]
  forbidden := [{0, 1, 2, 3}, {0, 1, 2, 4, 5}, {0, 1, 2, 10, 11, 12}, {0, 1, 4, 10, 11, 14}]
  maxima := [{0, 1, 2, 4, 10, 11}]

def cuspCert4 : CuspCertificate := (.split 0 (.split 19 .bad (.split 1 (.split 18 .bad (.split 16 .bad (.split 17 .bad (.split 5 .bad (.split 13 .bad (.split 12 .bad (.split 14 .bad (.split 3 .bad .covered)))))))) .covered)) .covered)

theorem cuspCover4 (U : Finset ℕ) (hd : cuspData4.DownClosed U)
    (h : ∀ b ∈ cuspData4.forbidden, ¬ b ⊆ U) : ∃ s ∈ cuspData4.maxima, U ⊆ s :=
  cuspCert4.sound cuspData4 U hd h ∅ cuspData4.coords (Finset.empty_subset _) hd.1 (by decide)

theorem cuspWeights4_check : cuspData4.weights = [[-2,-6,-4,-2],[-2,-2,-4,-2],[-2,-2,0,-2],[-2,-2,0,2],[-2,2,-4,-2],[-2,2,0,-2],[-2,2,0,2],[-2,2,4,-2],[-2,2,4,2],[-2,2,4,6],[2,-6,-4,-2],[2,-2,-4,-2],[2,-2,0,-2],[2,-2,0,2],[2,2,-4,-2],[2,2,0,-2],[2,2,0,2],[2,2,4,-2],[2,2,4,2],[2,2,4,6]] := by decide

/-- Level 5, in the coordinate order of H's weight table. -/
def cuspData5 : CuspData where
  weights := [standardWeight 5 5 [1] ++ standardWeight 5 5 [1,2],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [1,3],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [1,4],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [1,5],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [2,3],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [2,4],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [2,5],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [3,4],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [3,5],
    standardWeight 5 5 [1] ++ standardWeight 5 5 [4,5],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [1,2],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [1,3],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [1,4],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [1,5],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [2,3],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [2,4],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [2,5],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [3,4],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [3,5],
    standardWeight 5 5 [2] ++ standardWeight 5 5 [4,5],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [1,2],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [1,3],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [1,4],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [1,5],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [2,3],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [2,4],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [2,5],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [3,4],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [3,5],
    standardWeight 5 5 [3] ++ standardWeight 5 5 [4,5],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [1,2],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [1,3],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [1,4],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [1,5],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [2,3],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [2,4],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [2,5],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [3,4],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [3,5],
    standardWeight 5 5 [4] ++ standardWeight 5 5 [4,5],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [1,2],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [1,3],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [1,4],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [1,5],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [2,3],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [2,4],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [2,5],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [3,4],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [3,5],
    standardWeight 5 5 [5] ++ standardWeight 5 5 [4,5]]
  roots := [[5,0,0,0,0,0,0,0],[5,5,0,0,0,0,0,0],[5,5,5,0,0,0,0,0],[5,5,5,5,0,0,0,0],[0,5,0,0,0,0,0,0],[0,5,5,0,0,0,0,0],[0,5,5,5,0,0,0,0],[0,0,5,0,0,0,0,0],[0,0,5,5,0,0,0,0],[0,0,0,5,0,0,0,0],[0,0,0,0,5,0,0,0],[0,0,0,0,5,5,0,0],[0,0,0,0,5,5,5,0],[0,0,0,0,5,5,5,5],[0,0,0,0,0,5,0,0],[0,0,0,0,0,5,5,0],[0,0,0,0,0,5,5,5],[0,0,0,0,0,0,5,0],[0,0,0,0,0,0,5,5],[0,0,0,0,0,0,0,5]]
  simple := [10,14,17,19,0,4,7,9]
  forbidden := [{0, 1, 10, 11, 20, 21, 30, 31, 40, 41}, {0, 1, 2, 10, 11, 12, 20, 21, 22, 30, 31, 32}, {0, 1, 4, 10, 11, 14, 20, 21, 24, 30, 31, 34}, {0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16}, {0, 1, 2, 4, 5, 7, 10, 11, 12, 14, 15, 17}, {0, 1, 2, 4, 5, 10, 11, 12, 14, 15, 20, 21, 22, 24, 25}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}, {0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23}, {0, 1, 2, 3, 4, 5, 6, 10, 20, 30, 40}, {0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 20, 30, 40}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 20, 21, 24}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 20, 21, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20, 21, 22, 24, 30, 31}]
  maxima := [{0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 20, 21, 22, 24, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 20, 21, 22, 24, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 20, 21, 22, 24, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 20, 21, 22, 24, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20, 21, 24, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20, 21, 22, 30, 31}, {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20, 21, 22, 24, 30}, {0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 14, 15, 20, 21, 22, 24, 30, 31, 40}, {0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 20, 21, 22, 24, 30, 31, 40}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 20, 21, 22, 30}]

def cuspCert5 : CuspCertificate := (.split 0 (.split 49 .bad (.split 1 (.split 48 .bad (.split 39 .bad (.split 38 .bad (.split 46 .bad (.split 29 .bad (.split 47 .bad (.split 36 .bad (.split 28 .bad (.split 45 .bad (.split 37 .bad (.split 26 .bad (.split 19 .bad (.split 35 .bad (.split 43 .bad (.split 18 .bad (.split 27 .bad (.split 33 .bad (.split 25 .bad (.split 42 .bad (.split 44 .bad (.split 16 .bad (.split 17 .bad (.split 23 .bad (.split 32 .bad (.split 34 .bad (.split 9 .bad (.split 10 (.split 20 (.split 41 .bad (.split 2 (.split 4 (.split 5 (.split 3 (.split 11 (.split 12 (.split 21 (.split 8 (.split 40 .bad (.split 24 .bad (.split 31 .bad .covered))) (.split 30 (.split 14 (.split 6 (.split 40 .bad (.split 7 (.split 13 (.split 24 (.split 31 (.split 22 (.split 15 .bad .covered) .covered) .covered) .covered) .covered) .covered)) (.split 40 (.split 13 (.split 15 .bad .covered) .covered) .covered)) (.split 6 (.split 40 .bad .covered) .covered)) .covered)) (.split 40 (.split 8 .bad (.split 6 .bad (.split 15 (.split 13 .bad .covered) .covered))) .covered)) (.split 6 (.split 40 .bad (.split 21 (.split 7 (.split 8 (.split 24 .bad (.split 31 .bad .covered)) .covered) .covered) .covered)) .covered)) (.split 6 (.split 40 .bad .covered) .covered)) .covered) .covered) .covered) .covered)) .covered) .covered))))))))))))))))))))))))))) .covered)) .covered)

theorem cuspCover5 (U : Finset ℕ) (hd : cuspData5.DownClosed U)
    (h : ∀ b ∈ cuspData5.forbidden, ¬ b ⊆ U) : ∃ s ∈ cuspData5.maxima, U ⊆ s :=
  cuspCert5.sound cuspData5 U hd h ∅ cuspData5.coords (Finset.empty_subset _) hd.1 (by decide)

theorem cuspWeights5_check : cuspData5.weights = [[-4,-3,-2,-1,-3,-6,-4,-2],[-4,-3,-2,-1,-3,-1,-4,-2],[-4,-3,-2,-1,-3,-1,1,-2],[-4,-3,-2,-1,-3,-1,1,3],[-4,-3,-2,-1,2,-1,-4,-2],[-4,-3,-2,-1,2,-1,1,-2],[-4,-3,-2,-1,2,-1,1,3],[-4,-3,-2,-1,2,4,1,-2],[-4,-3,-2,-1,2,4,1,3],[-4,-3,-2,-1,2,4,6,3],[1,-3,-2,-1,-3,-6,-4,-2],[1,-3,-2,-1,-3,-1,-4,-2],[1,-3,-2,-1,-3,-1,1,-2],[1,-3,-2,-1,-3,-1,1,3],[1,-3,-2,-1,2,-1,-4,-2],[1,-3,-2,-1,2,-1,1,-2],[1,-3,-2,-1,2,-1,1,3],[1,-3,-2,-1,2,4,1,-2],[1,-3,-2,-1,2,4,1,3],[1,-3,-2,-1,2,4,6,3],[1,2,-2,-1,-3,-6,-4,-2],[1,2,-2,-1,-3,-1,-4,-2],[1,2,-2,-1,-3,-1,1,-2],[1,2,-2,-1,-3,-1,1,3],[1,2,-2,-1,2,-1,-4,-2],[1,2,-2,-1,2,-1,1,-2],[1,2,-2,-1,2,-1,1,3],[1,2,-2,-1,2,4,1,-2],[1,2,-2,-1,2,4,1,3],[1,2,-2,-1,2,4,6,3],[1,2,3,-1,-3,-6,-4,-2],[1,2,3,-1,-3,-1,-4,-2],[1,2,3,-1,-3,-1,1,-2],[1,2,3,-1,-3,-1,1,3],[1,2,3,-1,2,-1,-4,-2],[1,2,3,-1,2,-1,1,-2],[1,2,3,-1,2,-1,1,3],[1,2,3,-1,2,4,1,-2],[1,2,3,-1,2,4,1,3],[1,2,3,-1,2,4,6,3],[1,2,3,4,-3,-6,-4,-2],[1,2,3,4,-3,-1,-4,-2],[1,2,3,4,-3,-1,1,-2],[1,2,3,4,-3,-1,1,3],[1,2,3,4,2,-1,-4,-2],[1,2,3,4,2,-1,1,-2],[1,2,3,4,2,-1,1,3],[1,2,3,4,2,4,1,-2],[1,2,3,4,2,4,1,3],[1,2,3,4,2,4,6,3]] := by decide

end SelmerRank
