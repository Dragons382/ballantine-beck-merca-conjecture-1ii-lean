module

public import UpperBounds
public import SmallCases
public import OddTail77
public import MidCase40
public import MidCase42
public import MidCase44
public import MidCase46
public import MidCase48

/-! # FinalMiddle: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TripleFinite
open TriplePartition
lemma solution_of_loss_le_bad (n : ℕ) (hn : 0<n) (h : (lossSet n).card≤(badSet n).card) :
    Arxiv.«2408.13346».distinctCount 3 n≤Arxiv.«2408.13346».oddCount 3 n := by
  have h1 := nodupImages_le_good n hn
  have h2 := good_card n
  have h3 := goodOdd_le_oddImages n hn
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  rw [Arxiv.«2408.13346».exact_distinctCount,Arxiv.«2408.13346».exact_oddCount]
  omega
lemma even_range (n a b t : ℕ) (ha : a≤n) (hb : n≤b) (he : Even n) (heb : Even b) (hc : b<486)
    (hu : (upperEven b).length≤t) (hl : t≤lowCount a) : (lossSet n).card≤(badSet n).card :=
  (loss_even_upper n b hb he heb hc).trans (hu.trans (hl.trans ((lowCount_monotone ha).trans (lowCount_bound n))))
lemma odd_range (n a b t : ℕ) (ha : a≤n) (hb : n≤b) (he : Odd n) (heb : Odd b) (hc : b<77)
    (hu : (upperOdd b).length≤t) (hl : t≤lowCount a) : (lossSet n).card≤(badSet n).card :=
  (loss_odd_upper n b hb he heb hc).trans (hu.trans (hl.trans ((lowCount_monotone ha).trans (lowCount_bound n))))
theorem even_middle (n : ℕ) (hn : 50≤n) (ht : n<140) (he : Even n)
    (h50 : 404≤lowCount 50) (h52 : 546≤lowCount 52) (h56 : 947≤lowCount 56)
    (h64 : 2452≤lowCount 64) (h80 : 10002≤lowCount 80) (h110 : 29976≤lowCount 110) :
    Arxiv.«2408.13346».distinctCount 3 n≤Arxiv.«2408.13346».oddCount 3 n := by
  apply solution_of_loss_le_bad n (by omega)
  have hp := Nat.even_iff.mp he
  by_cases h : n≤50
  · exact even_range n 50 50 404 (by omega) h he (by decide) (by decide) (by rw [upper_even_50]) h50
  by_cases h : n≤54
  · exact even_range n 52 54 546 (by omega) h he (by decide) (by decide) (by rw [upper_even_54]) h52
  by_cases h : n≤62
  · exact even_range n 56 62 947 (by omega) h he (by decide) (by decide) (by rw [upper_even_62]) h56
  by_cases h : n≤78
  · exact even_range n 64 78 2452 (by omega) h he (by decide) (by decide) (by rw [upper_even_78]) h64
  by_cases h : n≤108
  · exact even_range n 80 108 10002 (by omega) h he (by decide) (by decide) (by rw [upper_even_108]) h80
  exact even_range n 110 138 29976 (by omega) (by omega) he (by decide) (by decide) (by rw [upper_even_138]) h110
theorem odd_middle (n : ℕ) (hn : 39≤n) (ht : n≤75) (he : Odd n)
    (h39 : 57≤lowCount 39) (h50 : 404≤lowCount 50) :
    Arxiv.«2408.13346».distinctCount 3 n≤Arxiv.«2408.13346».oddCount 3 n := by
  apply solution_of_loss_le_bad n (by omega)
  have hp := Nat.odd_iff.mp he
  by_cases h : n≤49
  · exact odd_range n 39 49 57 hn h he (by decide) (by decide) (by rw [upper_odd_49]) h39
  · exact odd_range n 50 75 404 (by omega) ht he (by decide) (by decide) (by rw [upper_odd_75]; decide) h50
end TripleFinite
namespace Arxiv.«2408.13346»
open TripleFinite
theorem fullWithEndpoints (n : ℕ) (hn : 21≤n)
    (h39 : 57≤lowCount 39) (h50 : 404≤lowCount 50) (h52 : 546≤lowCount 52) (h56 : 947≤lowCount 56)
    (h64 : 2452≤lowCount 64) (h80 : 10002≤lowCount 80) (h110 : 29976≤lowCount 110) :
    distinctCount 3 n≤oddCount 3 n := by
  by_cases ht : 140≤n
  · exact oddCount_three_ge_distinctCount_three_tail140 n ht
  by_cases hs : n≤38
  · exact oddCount_three_ge_distinctCount_three_small n hn hs
  by_cases ho : Odd n
  · by_cases hh : 77≤n
    · exact oddCount_three_ge_distinctCount_three_tail140_odd77 n ⟨hh,Nat.odd_iff.mp ho⟩
    · exact odd_middle n (by omega) (by have := Nat.odd_iff.mp ho; omega) ho h39 h50
  · have he : Even n := Nat.not_odd_iff_even.mp ho
    by_cases hs : n≤48
    · have hp := Nat.even_iff.mp he
      interval_cases n <;> first | omega | exact MidCase40.result | exact MidCase42.result | exact MidCase44.result | exact MidCase46.result | exact MidCase48.result
    · exact even_middle n (by have := Nat.even_iff.mp he; omega) (by omega) he h50 h52 h56 h64 h80 h110
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».fullWithEndpoints
