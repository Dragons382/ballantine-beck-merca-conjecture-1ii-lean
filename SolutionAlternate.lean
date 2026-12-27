module

public import FinalMiddle
public import PrefixWeights

/-! # SolutionAlternate: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section

/-! The exact Ballantine–Beck–Merca conjecture, Conjecture 1(ii).
The proof combines multiset reconstruction, injective compression into
collision-bearing distinct partitions, and independently checked finite bounds.
-/
namespace Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three_alternate (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n :=
  fullWithEndpoints n hn (le_trans (by decide : 57 ≤ 63) TripleFinite.lower39) (le_trans (by decide : 404 ≤ 444) TripleFinite.lower50)
    (le_trans (by decide : 546 ≤ 588) TripleFinite.lower52) (le_trans (by decide : 947 ≤ 1004) TripleFinite.lower56) (le_trans (by decide : 2452 ≤ 2532) TripleFinite.lower64)
    (le_trans (by decide : 10002 ≤ 10101) TripleFinite.lower80) (le_trans (by decide : 29976 ≤ 35199) TripleFinite.lower110)
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three_alternate
