module

public import Prefix

/-! # PrefixRows: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset Multiset
namespace TripleFinite
def prefixRowCode (l : List ℕ) : ℕ := (l.map (fun x => (2:ℕ)^x)).sum
def rowValid (r : List ℕ × List ℕ) : Bool :=
  decide (r.1.Sublist (List.range' 1 12)) && decide (r.2.Sublist r.1) && decide (¬(products r.2 2).Nodup)
def rowWeight (n : ℕ) (r : List ℕ × List ℕ) : ℕ :=
  if r.1.sum+13≤n then 1+(n-r.1.sum-25)/2 else 0
lemma row_prefix_mem (r : List ℕ × List ℕ) (hr : rowValid r=true) : r.1∈prefixSet := by
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at hr
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_sublists.mpr hr.1.1,decide_eq_true ?_⟩
  intro h
  have hle : (r.2 : Multiset ℕ)≤(r.1 : Multiset ℕ) := Multiset.coe_le.mpr hr.1.2.subperm
  have hh := Multiset.nodup_of_le (Multiset.map_le_map (Multiset.powersetCard_mono 2 hle)) (by rw [←products_eq]; exact Multiset.coe_nodup.mpr h)
  rw [←products_eq] at hh
  exact hr.2 (Multiset.coe_nodup.mp hh)
attribute [local irreducible] prefixSet tailIndex
set_option maxRecDepth 10000 in
theorem prefix_rows_lower (n : ℕ) (rows : List (List ℕ × List ℕ))
    (hv : rows.all rowValid=true) (hs : strictAdj (rows.map (fun r => prefixRowCode r.1))=true) :
    (rows.map (rowWeight n)).sum ≤ lowCount n := by
  classical
  let L := rows.map Prod.fst
  have hd : L.Nodup := by
    have hh := strictAdj_nodup _ hs
    change (rows.map (prefixRowCode ∘ Prod.fst)).Nodup at hh
    rw [←List.map_map] at hh
    exact hh.of_map _
  have hsubset : L.toFinset⊆prefixSet := by
    intro l hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    exact row_prefix_mem r (List.all_eq_true.mp hv _ hr)
  have hcard : (L.toFinset.sigma (tailIndex n)).card≤(tickets n).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨h1,h2⟩:= (Finset.mem_sigma (s:=L.toFinset) (t:=tailIndex n)).mp hx
    exact (Finset.mem_sigma (s:=prefixSet) (t:=tailIndex n)).mpr ⟨hsubset h1,h2⟩
  rw [Finset.card_sigma] at hcard
  unfold tickets at hcard
  rw [Finset.card_sigma] at hcard
  rw [List.sum_toFinset _ hd] at hcard
  have hnd : prefixList.Nodup := (List.Nodup.sublists (show (List.range' 1 12).Nodup by decide)).filter _
  rw [show (∑ a ∈ prefixSet, (tailIndex n a).card) = lowCount n from by
    unfold lowCount prefixSet
    rw [List.sum_toFinset _ hnd]
    congr 1
    apply List.map_congr_left
    intro l hl
    unfold tailIndex
    split <;> simp_all] at hcard
  refine le_trans ?_ hcard
  change (rows.map (rowWeight n)).sum ≤ ((rows.map Prod.fst).map fun l => (tailIndex n l).card).sum
  rw [List.map_map]
  apply le_of_eq
  congr 1
  apply List.map_congr_left
  intro r hr
  by_cases h : r.1.sum+13≤n <;> simp [rowWeight,tailIndex,Function.comp_apply,h]
end TripleFinite
#print axioms TripleFinite.prefix_rows_lower
