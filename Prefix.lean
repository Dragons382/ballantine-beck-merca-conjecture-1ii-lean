module

public import SmallSound

/-! # Prefix: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset Multiset
namespace TripleFinite
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def prefixList : List (List ℕ) :=
  ((List.range' 1 12).sublists).filter fun l => decide (¬(products l 2).Nodup)
def prefixSet := prefixList.toFinset
def tailIndex (n : ℕ) (l : List ℕ) : Finset ℕ :=
  if l.sum+13≤n then Finset.range (1+(n-l.sum-25)/2) else ∅
def tickets (n : ℕ) := prefixSet.sigma (tailIndex n)
def suffix (n : ℕ) (l : List ℕ) (m : ℕ) :=
  if m=0 then [n-l.sum] else [12+m,n-l.sum-(12+m)]
def witness (n : ℕ) (l : List ℕ) (m : ℕ) := l++suffix n l m
lemma prefix_mem {l : List ℕ} (hl : l∈prefixSet) :
    l.Pairwise (·<·) ∧ (∀ x∈l,1≤x ∧ x≤12) ∧ ¬(products l 2).Nodup := by
  have h := List.mem_filter.mp (List.mem_toFinset.mp hl)
  have hs := List.mem_sublists.mp h.1
  refine ⟨List.Pairwise.sublist hs (by decide), ?_, of_decide_eq_true h.2⟩
  intro x hx
  have hx' := hs.subset hx
  simp [List.mem_range'] at hx'
  omega
lemma suffix_spec {n : ℕ} {l : List ℕ} {m : ℕ} (hm : m∈tailIndex n l) :
    (suffix n l m).Pairwise (·<·) ∧ (∀ x∈suffix n l m,13≤x) ∧
    (suffix n l m).sum+l.sum=n ∧ (suffix n l m).length=if m=0 then 1 else 2 := by
  unfold tailIndex at hm
  split at hm
  next h =>
    have hr := Finset.mem_range.mp hm
    by_cases hz : m=0
    · subst m
      simp [suffix]
      omega
    · have ha : 25+2*m≤n-l.sum := by omega
      simp [suffix,hz]
      omega
  next h => simp at hm
lemma witness_spec {n : ℕ} {l : List ℕ} {m : ℕ}
    (hl : l∈prefixSet) (hm : m∈tailIndex n l) :
    (witness n l m).Pairwise (·<·) ∧
    (∀ x∈witness n l m,0<x) ∧ (witness n l m).sum=n := by
  obtain ⟨hp,hb,_⟩ := prefix_mem hl
  obtain ⟨hs,ht,hsum,_⟩ := suffix_spec hm
  unfold witness
  rw [List.pairwise_append,List.sum_append]
  refine ⟨⟨hp,hs,?_⟩,?_,by omega⟩
  · intro x hx y hy; have := (hb x hx).2; have := ht y hy; omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := (hb x h).1; omega
    · have := ht x h; omega
lemma witness_prefix {n : ℕ} {l : List ℕ} {m : ℕ}
    (hl : l∈prefixSet) (hm : m∈tailIndex n l) :
    (witness n l m).filter (fun x => x≤12)=l := by
  obtain ⟨_,hb,_⟩ := prefix_mem hl
  obtain ⟨_,ht,_,_⟩ := suffix_spec hm
  unfold witness
  rw [List.filter_append, List.filter_eq_self.mpr (fun x hx => by simp [(hb x hx).2])]
  have hz : (suffix n l m).filter (fun x => x≤12)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have h := List.mem_filter.mp hx
    have h' := ht x h.1
    simp at h
    omega
  rw [hz,List.append_nil]
lemma witness_inj {n : ℕ} {l k : List ℕ} {m j : ℕ}
    (hl : l∈prefixSet) (hk : k∈prefixSet) (hm : m∈tailIndex n l) (hj : j∈tailIndex n k)
    (he : witness n l m = witness n k j) : l=k ∧ m=j := by
  have h := congrArg (List.filter (fun x => x≤12)) he
  rw [witness_prefix hl hm,witness_prefix hk hj] at h
  subst k
  refine ⟨rfl,?_⟩
  have ht : suffix n l m = suffix n l j := List.append_cancel_left he
  have hlen := congrArg List.length ht
  rw [(suffix_spec hm).2.2.2,(suffix_spec hj).2.2.2] at hlen
  by_cases hz : m=0
  · simp [hz] at hlen
    omega
  · by_cases hjz:j=0
    · simp [hz,hjz] at hlen
    · simp [suffix,hz,hjz] at ht
      omega
lemma witness_bad {n : ℕ} {l : List ℕ} {m : ℕ}
    (hl : l∈prefixSet) (hm : m∈tailIndex n l) :
    ¬(TriplePartition.P3 (witness n l m : Multiset ℕ)).Nodup := by
  intro h
  obtain ⟨_,_,hp⟩ := prefix_mem hl
  have hprod : ¬ (((l:Multiset ℕ).powersetCard 2).map Multiset.prod).Nodup := by
    rw [←products_eq]
    exact fun h => hp (Multiset.coe_nodup.mp h)
  have hs : ∃ a t, suffix n l m = a::t := by
    unfold suffix
    split <;> simp
  obtain ⟨a,t,he⟩ := hs
  have hle : a::ₘ(l : Multiset ℕ) ≤ (witness n l m : Multiset ℕ) := by
    unfold witness
    rw [he,←Multiset.coe_add]
    change a::ₘ(l:Multiset ℕ) ≤ (l:Multiset ℕ) + a::ₘ(t:Multiset ℕ)
    rw [Multiset.add_cons]
    exact Multiset.cons_le_cons _ (Multiset.le_add_right _ _)
  have hn := Multiset.nodup_of_le (Multiset.map_le_map (Multiset.powersetCard_mono 3 hle)) h
  rw [Multiset.powersetCard_cons, Multiset.map_add,Multiset.map_map] at hn
  have hh := (Multiset.nodup_add.mp hn).2.1
  have hmap : ((l:Multiset ℕ).powersetCard 2).map (Multiset.prod ∘ Multiset.cons a) =
      (((l:Multiset ℕ).powersetCard 2).map Multiset.prod).map (a*·) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x hx
    simp
  rw [hmap] at hh
  exact hprod (hh.of_map _)
attribute [local irreducible] prefixSet tailIndex
noncomputable def ticketPartition {n : ℕ} (x : ↥(tickets n)) : ↥(TriplePartition.badSet n) := by
  have h := (Finset.mem_sigma (s:=prefixSet) (t:=tailIndex n)).mp (show x.val ∈ prefixSet.sigma (tailIndex n) from x.property)
  have hs := witness_spec h.1 h.2
  let p : Nat.Partition n := ⟨(witness n x.val.fst x.val.snd : Multiset ℕ),
    fun hx => hs.2.1 _ hx,by simpa using hs.2.2⟩
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,witness_bad h.1 h.2⟩⟩
  exact Multiset.coe_nodup.mpr hs.1.nodup
theorem ticketPartition_inj (n : ℕ) : Function.Injective (@ticketPartition n) := by
  intro x y h
  have hx := (Finset.mem_sigma (s:=prefixSet) (t:=tailIndex n)).mp (show x.val ∈ prefixSet.sigma (tailIndex n) from x.property)
  have hy := (Finset.mem_sigma (s:=prefixSet) (t:=tailIndex n)).mp (show y.val ∈ prefixSet.sigma (tailIndex n) from y.property)
  have he := congrArg (fun p : ↥(TriplePartition.badSet n) => p.val.parts) h
  have hp := Multiset.coe_eq_coe.mp he
  have heq := List.Perm.eq_of_pairwise (fun a b _ _ hab hba => Nat.le_antisymm hab hba)
    ((witness_spec hx.1 hx.2).1.imp fun h => le_of_lt h)
    ((witness_spec hy.1 hy.2).1.imp fun h => le_of_lt h) hp
  obtain ⟨h1,h2⟩ := witness_inj hx.1 hy.1 hx.2 hy.2 heq
  apply Subtype.ext
  cases x with | mk x hx =>
    cases y with | mk y hy =>
      cases x
      cases y
      simp at h1 h2
      congr
def lowCount (n : ℕ) : ℕ := (prefixList.map fun l => if l.sum+13≤n then 1+(n-l.sum-25)/2 else 0).sum
theorem lowCount_bound (n : ℕ) : lowCount n ≤ (TriplePartition.badSet n).card := by
  have hc : (tickets n).card ≤ (TriplePartition.badSet n).card :=
    Finset.card_le_card_of_injective (ticketPartition_inj n)
  unfold tickets at hc
  rw [Finset.card_sigma] at hc
  have hnd : prefixList.Nodup := (List.Nodup.sublists (show (List.range' 1 12).Nodup by decide)).filter _
  rw [show (∑ a ∈ prefixSet, (tailIndex n a).card) = lowCount n from by
    unfold lowCount prefixSet
    rw [List.sum_toFinset _ hnd]
    congr 1
    apply List.map_congr_left
    intro l hl
    unfold tailIndex
    split <;> simp_all]
    at hc
  exact hc
end TripleFinite
#print axioms TripleFinite.lowCount_bound

namespace TripleFinite
def prefixBlock (r : List ℕ) : List (List ℕ) :=
  (((List.range' 1 8).sublists).map (· ++ r)).filter fun l => decide (¬(products l 2).Nodup)
def lowBlock (n : ℕ) (r : List ℕ) : ℕ :=
  ((prefixBlock r).map fun l => if l.sum+13≤n then 1+(n-l.sum-25)/2 else 0).sum
lemma lowCount_blocks (n : ℕ) : lowCount n = (((List.range' 9 4).sublists).map (lowBlock n)).sum := by
  unfold lowCount prefixList
  rw [show List.range' 1 12 = List.range' 1 8 ++ List.range' 9 4 by decide,List.sublists_append]
  change (((((List.range' 9 4).sublists).flatMap fun r => ((List.range' 1 8).sublists).map (· ++ r)).filter fun l => decide (¬(products l 2).Nodup)).map fun l => if l.sum+13≤n then 1+(n-l.sum-25)/2 else 0).sum=_
  rw [List.filter_flatMap,List.map_flatMap]
  generalize (List.range' 9 4).sublists = l
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
    rfl
lemma lowCount_monotone : Monotone lowCount := by
  intro a b hab
  unfold lowCount
  generalize prefixList = l
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.sum_cons]
    have H : (if x.sum+13≤a then 1+(a-x.sum-25)/2 else 0) ≤
      (if x.sum+13≤b then 1+(b-x.sum-25)/2 else 0) := by
      split <;> split <;> omega
    omega
end TripleFinite
#print axioms TripleFinite.lowCount_blocks
#print axioms TripleFinite.lowCount_monotone

namespace TripleFinite
def upperEven (n : ℕ) : List (List ℕ) := tuples Odd 0 2 n 1 ++ tuples Odd 0 6 n 1
def bump (d : ℕ) (l : List ℕ) : List ℕ :=
  match l.reverse with | [] => [] | a::t => (a+d)::t |>.reverse
lemma bump_spec (d : ℕ) (hd : Even d) (l : List ℕ) (hn : 0<l.length)
    (hp : l.Pairwise (·≤·)) (ho : ∀ x∈l,Odd x) (hpos : ∀ x∈l,0<x) :
    (bump d l).length=l.length ∧ (bump d l).sum=l.sum+d ∧
    (bump d l).Pairwise (·≤·) ∧ (∀ x∈bump d l, Odd x) ∧ (∀ x∈bump d l,0<x) := by
  have h : l.reverse≠[] := by intro H; have hlen := congrArg List.length H; simp only [List.length_reverse,List.length_nil] at hlen; omega
  obtain ⟨a,t,he⟩ : ∃ a t,l.reverse=a::t := List.exists_cons_of_ne_nil h
  have hr : l=(a::t).reverse := by rw [←he,List.reverse_reverse]
  have hs : (a::t).Pairwise (·≥·) := by
    rw [←he,List.pairwise_reverse]
    exact hp
  have ha : a∈l := by rw [hr]; simp
  have hat := (List.pairwise_cons.mp hs).1
  have htail := (List.pairwise_cons.mp hs).2
  have heven := (ho a ha).add_even hd
  unfold bump
  rw [he]
  refine ⟨by rw [hr]; simp, by rw [hr]; simp; omega, ?_, ?_, ?_⟩
  · rw [List.pairwise_reverse]
    exact List.pairwise_cons.mpr ⟨fun x hx=> by have := hat x hx; omega,htail⟩
  · intro x hx
    simp only [List.mem_reverse,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact heven
    · exact ho x (by rw [hr]; simp [hx])
  · intro x hx
    simp only [List.mem_reverse,List.mem_cons] at hx
    rcases hx with rfl|hx
    · have := hpos a ha; omega
    · exact hpos x (by rw [hr]; simp [hx])
lemma bump_inj (d : ℕ) : Function.Injective (bump d) := by
  intro l k h
  have he := congrArg List.reverse h
  unfold bump at he
  cases hl : l.reverse <;> cases hk : k.reverse <;> simp [hl,hk] at he
  · rw [←List.reverse_reverse l,hl,←List.reverse_reverse k,hk]
  · rename_i a t b u
    have h1 : a=b := by omega
    rw [←List.reverse_reverse l,hl,←List.reverse_reverse k,hk,h1,he.2]
lemma odd_sum_mod (l : List ℕ) (h : ∀ x∈l,Odd x) :
  l.sum%2=l.length%2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := Nat.odd_iff.mp (h a (by simp))
    have hb := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons]
    omega
theorem loss_even_upper (n b : ℕ) (hn : n≤b) (he : Even n) (hb : Even b) (hcap : b<486) :
    (TriplePartition.lossSet n).card ≤ (upperEven b).length := by
  classical
  let f : Nat.Partition n → List ℕ := fun p => bump (b-n) p.parts.sort
  have hd : Even (b-n) := by
    rw [Nat.even_iff] at he hb ⊢
    omega
  have hmaps : Set.MapsTo f (↑(TriplePartition.lossSet n)) (↑(upperEven b).toFinset) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hodd : ∀ x∈p.parts.sort,Odd x := fun x hx => h.1 x ((Multiset.mem_sort _).mp hx)
    have hpos : ∀ x∈p.parts.sort,0<x := fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx)
    have hsum : p.parts.sort.sum=n := by
      have H := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
      simpa only [Multiset.sum_coe,p.parts_sum] using H
    have hpar := odd_sum_mod _ hodd
    rw [hsum,Multiset.length_sort] at hpar
    have hlen : p.parts.card=2∨p.parts.card=6 := by
      have hk := h.2.1
      simp [TriplePartition.exceptional] at hk
      rw [Nat.even_iff] at he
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
    unfold upperEven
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
end TripleFinite
#print axioms TripleFinite.loss_even_upper
namespace TripleFinite
def tupleCount : ℕ → ℕ → ℕ → ℕ
| 0,n,_ => if n=0 then 1 else 0
| k+1,n,lo => (((List.range (n+1)).filter fun a => decide (lo≤a ∧ Odd a ∧ a*(k+1)≤n)).map fun a => tupleCount k (n-a) a).sum
theorem tupleCount_eq (k n lo : ℕ) : tupleCount k n lo=(tuples Odd 0 k n lo).length := by
  induction k generalizing n lo with
  | zero => simp [tupleCount,tuples]; split <;> simp_all
  | succ k ih =>
    simp only [tupleCount,tuples,List.length_flatMap,List.length_map,Nat.add_zero]
    simp only [ih]
end TripleFinite
#print axioms TripleFinite.tupleCount_eq
