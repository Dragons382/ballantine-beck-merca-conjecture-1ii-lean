module

public import SmallSound

/-! # OddTail77: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace TriplePartition
open Multiset Finset
noncomputable section
theorem feasible_tiny_odd77 {k n : ℕ} (a : Fin k → ℕ) (hweight : n = 2*(∑ i, a i)+k)
    (hn : 77 ≤ n ∧ n % 2 = 1) (hk : k ∈ tinyExceptional) :
    16 + ∑ i, baseVal a i ≤ n := by
  have h := baseVal_sum a
  have hc : k*k+12*k+32≤77 := by
    simp [tinyExceptional] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega
  omega

def tinyPartition_odd77 {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 77 ≤ n ∧ n % 2 = 1) : Nat.Partition n where
  parts := (tailSet n (halfFun p rfl)).val
  parts_pos := by
    intro x hx
    rcases Finset.mem_union.mp (show x ∈ tailSet n (halfFun p rfl) from hx) with h | h
    · simp [fixed] at h
      omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have hh := tailVal_ge_seven (n := n) (halfFun p rfl) i
      omega
  parts_sum := by
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id'] using
      tailSet_sum (n := n) (halfFun p rfl) (halfFun_mono p rfl) (cutoff_tiny hk).1
        (feasible_tiny_odd77 _ (halfFun_weight p rfl ho) hn hk)

theorem tinyPartition_inj_odd77 {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts, Odd x) (hq : ∀ x∈q.parts, Odd x)
    (hpk : p.parts.card∈tinyExceptional) (hqk : q.parts.card∈tinyExceptional)
    (hn : 77≤n ∧ n%2=1)
    (he : tinyPartition_odd77 p hp hpk hn = tinyPartition_odd77 q hq hqk hn) : p=q := by
  have hval := congrArg Nat.Partition.parts he
  change (tailSet n (halfFun p rfl)).val = (tailSet n (halfFun q rfl)).val at hval
  have hs : tailSet n (halfFun p rfl) = tailSet n (halfFun q rfl) := Finset.val_inj.mp hval
  have hcard := congrArg Finset.card hs
  rw [tailSet_card _ (halfFun_mono p rfl),tailSet_card _ (halfFun_mono q rfl)] at hcard
  have hk : q.parts.card=p.parts.card := by omega
  have hf : halfFun p (rfl : p.parts.card=p.parts.card) = halfFun q hk := by
    apply tailSet_injective (halfFun_mono p rfl) (halfFun_mono q hk)
      (halfFun_weight p rfl hp) (halfFun_weight q hk hq)
    exact hs.trans (halfFun_tailSet_eq q rfl hk)
  exact halfFun_inj p q hp hq rfl hk hf

theorem tinyPartition_contains_fixed_odd77 {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 77 ≤ n ∧ n % 2 = 1) : fixed.val ≤ (tinyPartition_odd77 p ho hk hn).parts :=
  Finset.val_le_iff.mpr (tailSet_contains_fixed _)

theorem tinyPartition_nodup_odd77 {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 77 ≤ n ∧ n % 2 = 1) : (tinyPartition_odd77 p ho hk hn).parts.Nodup :=
  (tailSet n (halfFun p rfl)).nodup



theorem tiny_mid_ne_odd77 {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts,Odd x) (hq : ∀ x∈q.parts,Odd x)
    (hpk : p.parts.card ∈ tinyExceptional) (hqk : q.parts.card=27)
    (hqz : q.parts.count 1≤2) (hn : 77≤n ∧ n%2=1) :
    tinyPartition_odd77 p hp hpk hn ≠ midPartition q hq hqk hqz := by
  intro he
  obtain ⟨x,hx,hnot⟩ := (midPartition_properties q hq hqk hqz).2.1
  have hmem : x∈(tinyPartition_odd77 p hp hpk hn).parts :=
    Multiset.mem_of_le (tinyPartition_contains_fixed_odd77 _ _ _ _) hx
  rw [he] at hmem
  exact hnot hmem

theorem tiny_big_ne_odd77 {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts,Odd x) (hq : ∀ x∈q.parts,Odd x)
    (hpk : p.parts.card ∈ tinyExceptional) (hqk : q.parts.card=486)
    (hqz : q.parts.count 1≤2) (hn : 77≤n ∧ n%2=1) :
    tinyPartition_odd77 p hp hpk hn ≠ bigPartition q hq hqk hqz := by
  intro he
  have hmem : 3∈(tinyPartition_odd77 p hp hpk hn).parts :=
    Multiset.mem_of_le (tinyPartition_contains_fixed_odd77 _ _ _ _) (by decide)
  rw [he] at hmem
  exact (bigPartition_properties q hq hqk hqz).2.1 hmem

def tailMap140_odd77 {n : ℕ} (hn : 77≤n ∧ n%2=1) (p : ↥(lossSet n)) : ↥(badSet n) := by
  have hp := (Finset.mem_filter.mp p.property).2
  by_cases h27 : p.val.parts.card=27
  · refine ⟨midPartition p.val hp.1 h27 hp.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h := midPartition_properties p.val hp.1 h27 hp.2.2
    exact ⟨h.1,h.2.2⟩
  · by_cases h486 : p.val.parts.card=486
    · refine ⟨bigPartition p.val hp.1 h486 hp.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hb := bigPartition_properties p.val hp.1 h486 hp.2.2
      exact ⟨hb.1,hb.2.2⟩
    · have hs := (exceptional_tiny_mid_big hp.2.1).resolve_right (fun h => h.elim h27 h486)
      refine ⟨tinyPartition_odd77 p.val hp.1 hs hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      refine ⟨tinyPartition_nodup_odd77 _ _ _ _,collision_of_fixed _ ?_⟩
      have hf := tinyPartition_contains_fixed_odd77 p.val hp.1 hs hn
      exact (show ({1,2,3,4,6}:Multiset ℕ) ≤ fixed.val from by decide).trans hf

theorem tailMap140_inj_odd77 {n : ℕ} (hn : 77≤n ∧ n%2=1) : Function.Injective (tailMap140_odd77 hn) := by
  intro p q h
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  have hh := congrArg Subtype.val h
  apply Subtype.ext
  by_cases pk27 : p.val.parts.card=27
  · by_cases qk27 : q.val.parts.card=27
    · simp only [tailMap140_odd77,pk27,qk27,dif_pos] at hh
      exact midPartition_inj _ _ hp.1 hq.1 pk27 qk27 hp.2.2 hq.2.2 hh
    · by_cases qk486 : q.val.parts.card=486
      · simp only [tailMap140_odd77,pk27,qk27,qk486,dif_pos,dif_neg] at hh
        exact False.elim (mid_big_ne _ _ hp.1 hq.1 pk27 qk486 hp.2.2 hq.2.2 hh)
      · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
        simp only [tailMap140_odd77,pk27,qk27,qk486,dif_pos,dif_neg] at hh
        exact False.elim (tiny_mid_ne_odd77 _ _ hq.1 hp.1 qs pk27 hp.2.2 hn hh.symm)
  · by_cases pk486 : p.val.parts.card=486
    · by_cases qk27 : q.val.parts.card=27
      · simp only [tailMap140_odd77,pk27,pk486,qk27,dif_pos,dif_neg] at hh
        exact False.elim (mid_big_ne _ _ hq.1 hp.1 qk27 pk486 hq.2.2 hp.2.2 hh.symm)
      · by_cases qk486 : q.val.parts.card=486
        · simp only [tailMap140_odd77,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact bigPartition_inj _ _ hp.1 hq.1 pk486 qk486 hp.2.2 hq.2.2 hh
        · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
          simp only [tailMap140_odd77,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact False.elim (tiny_big_ne_odd77 _ _ hq.1 hp.1 qs pk486 hp.2.2 hn hh.symm)
    · have ps := (exceptional_tiny_mid_big hp.2.1).resolve_right (fun h => h.elim pk27 pk486)
      by_cases qk27 : q.val.parts.card=27
      · simp only [tailMap140_odd77,pk27,pk486,qk27,dif_pos,dif_neg] at hh
        exact False.elim (tiny_mid_ne_odd77 _ _ hp.1 hq.1 ps qk27 hq.2.2 hn hh)
      · by_cases qk486 : q.val.parts.card=486
        · simp only [tailMap140_odd77,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact False.elim (tiny_big_ne_odd77 _ _ hp.1 hq.1 ps qk486 hq.2.2 hn hh)
        · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
          simp only [tailMap140_odd77,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact tinyPartition_inj_odd77 _ _ hp.1 hq.1 ps qs hn hh

theorem tail_loss_le_bad140_odd77 (n : ℕ) (hn : 77≤n ∧ n%2=1) :
    (lossSet n).card ≤ (badSet n).card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (tailMap140_odd77 hn) (tailMap140_inj_odd77 hn)

theorem infinite_tail_solution140_odd77 (n : ℕ) (hn : 77≤n ∧ n%2=1) :
    (nodupImages n).card ≤ (oddImages n).card := by
  have hpos : 0<n := by omega
  have h1 := nodupImages_le_good n hpos
  have h2 := good_card n
  have h3 := goodOdd_le_oddImages n hpos
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  have h6 := tail_loss_le_bad140_odd77 n hn
  omega
end
end TriplePartition

namespace Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three_tail140_odd77 (n : ℕ) (hn : 77 ≤ n ∧ n % 2 = 1) :
    distinctCount 3 n ≤ oddCount 3 n := by
  rw [exact_oddCount,exact_distinctCount]
  exact TriplePartition.infinite_tail_solution140_odd77 n hn
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three_tail140_odd77
