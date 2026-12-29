module

public import FinalMiddle
public import PrefixExplicit

/-! # Solution: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section

/-! The exact Ballantine–Beck–Merca conjecture, Conjecture 1(ii).
The proof combines multiset reconstruction, injective compression into
collision-bearing distinct partitions, and independently checked finite bounds.
-/
namespace Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n :=
  fullWithEndpoints n hn PrefixExplicit.finalLower39 PrefixExplicit.finalLower50
    PrefixExplicit.finalLower52 PrefixExplicit.finalLower56 PrefixExplicit.finalLower64
    PrefixExplicit.finalLower80 PrefixExplicit.finalLower110
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three

namespace BBM2024
open Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n :=
  Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three n hn
end BBM2024
#print axioms BBM2024.oddCount_three_ge_distinctCount_three
