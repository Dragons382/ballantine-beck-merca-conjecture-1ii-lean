module

public import Prefix

/-! # OddMid: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset Multiset
namespace TripleFinite
def upperOdd (n : ℕ) : List (List ℕ) := tuples Odd 0 1 n 1 ++ tuples Odd 0 3 n 1
lemma three_card_le_sum (m : Multiset ℕ) (h : ∀ x∈m,3≤x) : 3*m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha:=h a (by simp)
    have hm:=ih (fun x hx=>h x (by simp [hx]))
    simp only [Multiset.card_cons,Multiset.sum_cons]
    omega
lemma mid_min77 {n : ℕ} (p : TriplePartition.MidInput n) : 77≤n := by
  have h := three_card_le_sum p.rest (fun x hx => by have := (p.hrest x hx).2; omega)
  have := p.hcard
  have := p.hsum
  have := p.hz
  omega
theorem loss_odd_upper (n b : ℕ) (hn : n≤b) (he : Odd n) (hb : Odd b) (hcap : b<77) :
    (TriplePartition.lossSet n).card ≤ (upperOdd b).length := by
  classical
  let f : Nat.Partition n → List ℕ := fun p => bump (b-n) p.parts.sort
  have hd : Even (b-n) := by
    rw [Nat.odd_iff] at he hb
    rw [Nat.even_iff]
    omega
  have hmaps : Set.MapsTo f (↑(TriplePartition.lossSet n)) (↑(upperOdd b).toFinset) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hodd : ∀ x∈p.parts.sort,Odd x := fun x hx => h.1 x ((Multiset.mem_sort _).mp hx)
    have hpos : ∀ x∈p.parts.sort,0<x := fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx)
    have hsum : p.parts.sort.sum=n := by
      have H := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
      simpa only [Multiset.sum_coe,p.parts_sum] using H
    have hpar := odd_sum_mod _ hodd
    rw [hsum,Multiset.length_sort] at hpar
    have hnot27 : p.parts.card≠27 := by
      intro ht
      have hm:=mid_min77 (TriplePartition.midInputOf p h.1 ht h.2.2)
      omega
    have hlen : p.parts.card=1∨p.parts.card=3 := by
      have hk := h.2.1
      simp [TriplePartition.exceptional] at hk
      rw [Nat.odd_iff] at he
      have hc := sorted_length_le n p
      omega
    have hor : 0<p.parts.sort.length := by simp; omega
    have H := bump_spec (b-n) hd p.parts.sort hor (Multiset.pairwise_sort p.parts (·≤·)) hodd hpos
    have hgood := good_of_pairwise Odd 0 1 _ (by simpa using H.2.2.1) H.2.2.2.1
      (fun x hx=> by have := H.2.2.2.2 x hx; omega)
    have Hmem : f p∈tuples Odd 0 p.parts.card b 1 := by
      apply (mem_tuples _ _ _ _ _ _).mpr
      refine ⟨by simpa [f] using H.1, ?_,hgood⟩
      unfold f
      omega
    apply List.mem_toFinset.mpr
    unfold upperOdd
    apply List.mem_append.mpr
    rcases hlen with hh|hh
    · exact Or.inl (by simpa [hh] using Hmem)
    · exact Or.inr (by simpa [hh] using Hmem)
  have hinj : Set.InjOn f (↑(TriplePartition.lossSet n)) := by
    intro p hp q hq hh
    have hs := bump_inj (b-n) hh
    apply Nat.Partition.ext
    rw [←Multiset.sort_eq p.parts (·≤·),←Multiset.sort_eq q.parts (·≤·),hs]
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (List.toFinset_card_le _)
lemma upperOdd_eq (n : ℕ) : (upperOdd n).length=tupleCount 1 n 1+tupleCount 3 n 1 := by
  simp [upperOdd,tupleCount_eq]
end TripleFinite
#print axioms TripleFinite.loss_odd_upper
