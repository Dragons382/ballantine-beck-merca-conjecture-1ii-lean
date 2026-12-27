module

public import Mathlib

/-! # SmallSound: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section

open Finset
namespace TriplePartition

def fixed : Finset ℕ := {1,2,3,4,6}
def exceptional : Finset ℕ := {1,2,3,6,27,486}

def baseVal {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : ℕ := a i + i.val + 7

def slackVal {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : ℕ :=
  n - (16 + ∑ i, baseVal a i)

def tailVal {k : ℕ} (n : ℕ) (a : Fin k → ℕ) (i : Fin k) : ℕ :=
  baseVal a i + if i.val + 1 = k then slackVal n a else 0

theorem fixed_sum : ∑ x ∈ fixed, x = 16 := by decide

theorem cutoff {k : ℕ} (hk : k ∈ exceptional) : 0 < k ∧ k*k+12*k+32 ≤ 242060 := by
  simp [exceptional] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem tailVal_ge_seven {k n : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    7 ≤ tailVal n a i := by unfold tailVal baseVal; omega

theorem baseVal_strictMono {k : ℕ} (a : Fin k → ℕ) (ha : Monotone a) :
    StrictMono (baseVal a) := by
  intro i j hij
  have h := ha (le_of_lt hij)
  have hval : i.val < j.val := hij
  unfold baseVal
  omega

theorem tailVal_strictMono {k n : ℕ} (a : Fin k → ℕ) (ha : Monotone a) :
    StrictMono (tailVal n a) := by
  intro i j hij
  have hi : i.val + 1 ≠ k := by have hj := j.isLt; have h : i.val < j.val := hij; omega
  have hb := baseVal_strictMono a ha hij
  unfold tailVal
  rw [if_neg hi, add_zero]
  omega

theorem finSum (k : ℕ) : 2 * (∑ i : Fin k, i.val) + k = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

theorem baseVal_sum {k : ℕ} (a : Fin k → ℕ) :
    2 * (∑ i, baseVal a i) = 2 * (∑ i, a i) + k*k + 13*k := by
  unfold baseVal
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := finSum k
  simp only [Nat.cast_id] at *
  omega

theorem feasible {k n : ℕ} (a : Fin k → ℕ) (hweight : n = 2*(∑ i, a i)+k)
    (hn : 242060 ≤ n) (hk : k ∈ exceptional) :
    16 + ∑ i, baseVal a i ≤ n := by
  have h := baseVal_sum a
  have hc := (cutoff hk).2
  omega

theorem tailVal_sum {k n : ℕ} (a : Fin k → ℕ) (hk : 0 < k)
    (hfeas : 16 + ∑ i, baseVal a i ≤ n) :
    16 + ∑ i, tailVal n a i = n := by
  unfold tailVal
  rw [Finset.sum_add_distrib]
  have h : (∑ i : Fin k, if i.val+1=k then slackVal n a else 0) = slackVal n a := by
    cases k with
    | zero => omega
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      rw [show (∑ i : Fin k, if (i.castSucc).val + 1 = k+1 then slackVal n a else 0) = 0 from by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := i.isLt
        simp only [Fin.val_castSucc]
        split <;> omega]
      simp
  rw [h]
  unfold slackVal
  omega

def tailSet {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : Finset ℕ :=
  fixed ∪ (Finset.univ.image (tailVal n a))

theorem tailSet_disjoint {k n : ℕ} (a : Fin k → ℕ) :
    Disjoint fixed (Finset.univ.image (tailVal n a)) := by
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  have hge := tailVal_ge_seven (n := n) a i
  simp [fixed] at hx
  omega

theorem tailSet_card {k n : ℕ} (a : Fin k → ℕ) (ha : Monotone a) :
    (tailSet n a).card = k+5 := by
  unfold tailSet
  rw [Finset.card_union_of_disjoint (tailSet_disjoint a),
    Finset.card_image_of_injective _ (tailVal_strictMono a ha).injective,
    Finset.card_univ, Fintype.card_fin]
  simp [fixed]
  omega

theorem tailSet_sum {k n : ℕ} (a : Fin k → ℕ) (ha : Monotone a)
    (hk : 0 < k) (hfeas : 16 + ∑ i, baseVal a i ≤ n) :
    ∑ x ∈ tailSet n a, x = n := by
  unfold tailSet
  rw [Finset.sum_union (tailSet_disjoint a), fixed_sum, Finset.sum_image]
  · exact tailVal_sum a hk hfeas
  · exact fun i _ j _ h => (tailVal_strictMono a ha).injective h

def smallExceptional : Finset ℕ := {1,2,3,6,27}

theorem cutoff_small {k : ℕ} (hk : k ∈ smallExceptional) :
    0 < k ∧ k*k+12*k+32 ≤ 1085 := by
  simp [smallExceptional] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem feasible_small {k n : ℕ} (a : Fin k → ℕ) (hweight : n = 2*(∑ i, a i)+k)
    (hn : 1085 ≤ n) (hk : k ∈ smallExceptional) :
    16 + ∑ i, baseVal a i ≤ n := by
  have h := baseVal_sum a
  have hc := (cutoff_small hk).2
  omega

theorem tailSet_injective {k n : ℕ} {a b : Fin k → ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (hwa : n = 2*(∑ i, a i)+k) (hwb : n = 2*(∑ i, b i)+k)
    (he : tailSet n a = tailSet n b) : a = b := by
  let A := Finset.univ.image (tailVal n a)
  have hcard : A.card = k := by
    unfold A
    rw [Finset.card_image_of_injective _ (tailVal_strictMono a ha).injective]
    simp
  have hfs : ∀ i, tailVal n a i ∈ A := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hgs : ∀ i, tailVal n b i ∈ A := by
    intro i
    have hmem : tailVal n b i ∈ tailSet n b :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
    rw [← he] at hmem
    rcases Finset.mem_union.mp hmem with hf | hg
    · have hge := tailVal_ge_seven (n := n) b i
      simp [fixed] at hf
      omega
    · exact hg
  have hv : tailVal n a = tailVal n b :=
    (Finset.orderEmbOfFin_unique hcard hfs (tailVal_strictMono a ha)).trans
      (Finset.orderEmbOfFin_unique hcard hgs (tailVal_strictMono b hb)).symm
  have hbase : (∑ i, baseVal a i) = ∑ i, baseVal b i := by
    have h1 := baseVal_sum a
    have h2 := baseVal_sum b
    omega
  have hslack : slackVal n a = slackVal n b := by simp [slackVal,hbase]
  funext i
  have hi := congrFun hv i
  unfold tailVal baseVal at hi
  rw [hslack] at hi
  omega

theorem tailSet_contains_fixed {k n : ℕ} (a : Fin k → ℕ) : fixed ⊆ tailSet n a := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

theorem tailSet_contains_three {k n : ℕ} (a : Fin k → ℕ) : 3 ∈ tailSet n a :=
  tailSet_contains_fixed a (by decide)

def halfParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.map fun x => (x-1)/2

def halfList {n : ℕ} (p : Nat.Partition n) : List ℕ := (halfParts p).sort

lemma halfList_length {n : ℕ} (p : Nat.Partition n) :
    (halfList p).length = p.parts.card := by simp [halfList,halfParts]

def halfFun {n k : ℕ} (p : Nat.Partition n) (hk : p.parts.card=k) :
    Fin k → ℕ := fun i => (halfList p).get ⟨i.val, by rw [halfList_length,hk]; exact i.isLt⟩

lemma halfFun_list {n k : ℕ} (p : Nat.Partition n) (hk : p.parts.card=k) :
    List.ofFn (halfFun p hk) = halfList p := by
  apply List.ext_getElem
  · simp [halfList_length,hk]
  · intro i hi1 hi2
    simp [halfFun]

lemma halfFun_mono {n k : ℕ} (p : Nat.Partition n) (hk : p.parts.card=k) :
    Monotone (halfFun p hk) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he|hlt
  · rw [he]
  · have hp := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort (halfParts p) (·≤·))
    have hil : i.val < (halfList p).length := by rw [halfList_length,hk]; exact i.isLt
    have hjl : j.val < (halfList p).length := by rw [halfList_length,hk]; exact j.isLt
    exact hp i.val j.val hil hjl hlt

lemma halves_sum (M : Multiset ℕ) (ho : ∀ x∈M, Odd x) :
    2*(M.map (fun x => (x-1)/2)).sum + M.card = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    have hx := Nat.odd_iff.mp (ho x (Multiset.mem_cons_self _ _))
    have hM := ih (fun y hy => ho y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons]
    omega

lemma halfFun_weight {n k : ℕ} (p : Nat.Partition n) (hk : p.parts.card=k)
    (ho : ∀ x∈p.parts, Odd x) :
    n = 2*(∑ i, halfFun p hk i)+k := by
  have hl := congrArg List.sum (halfFun_list p hk)
  rw [List.sum_ofFn] at hl
  have hco : (↑(halfList p) : Multiset ℕ) = halfParts p := by simp [halfList]
  have hsum := congrArg Multiset.sum hco
  simp only [Multiset.sum_coe] at hsum
  have hh := halves_sum p.parts ho
  change 2*(halfParts p).sum + p.parts.card = p.parts.sum at hh
  rw [p.parts_sum,hk] at hh
  omega

lemma halfRecover {n : ℕ} (p : Nat.Partition n) (ho : ∀ x∈p.parts, Odd x) :
    (halfParts p).map (fun x => 2*x+1) = p.parts := by
  unfold halfParts
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' p.parts]
  apply Multiset.map_congr rfl
  intro x hx
  have h := Nat.odd_iff.mp (ho x hx)
  simp only [Function.comp_apply]
  omega

theorem halfFun_inj {n k : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts, Odd x) (hq : ∀ x∈q.parts, Odd x)
    (hpk : p.parts.card=k) (hqk : q.parts.card=k)
    (he : halfFun p hpk = halfFun q hqk) : p=q := by
  have hl : halfList p = halfList q := by
    rw [←halfFun_list p hpk,←halfFun_list q hqk,he]
  have hm : halfParts p = halfParts q := by
    rw [← Multiset.sort_eq (halfParts p) (·≤·),← Multiset.sort_eq (halfParts q) (·≤·)]
    exact congrArg (fun l : List ℕ => (l : Multiset ℕ)) hl
  apply Nat.Partition.ext
  rw [←halfRecover p hp,←halfRecover q hq,hm]

def smallPartition {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ smallExceptional)
    (hn : 1085 ≤ n) : Nat.Partition n where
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
      tailSet_sum (n := n) (halfFun p rfl) (halfFun_mono p rfl) (cutoff_small hk).1
        (feasible_small _ (halfFun_weight p rfl ho) hn hk)

lemma halfFun_tailSet_eq {n k l : ℕ} (p : Nat.Partition n)
    (hk : p.parts.card=k) (hl : p.parts.card=l) :
    tailSet n (halfFun p hk) = tailSet n (halfFun p hl) := by
  subst k
  subst l
  rfl

theorem smallPartition_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts, Odd x) (hq : ∀ x∈q.parts, Odd x)
    (hpk : p.parts.card∈smallExceptional) (hqk : q.parts.card∈smallExceptional)
    (hn : 1085≤n)
    (he : smallPartition p hp hpk hn = smallPartition q hq hqk hn) : p=q := by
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

theorem smallPartition_contains_fixed {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ smallExceptional)
    (hn : 1085 ≤ n) : fixed.val ≤ (smallPartition p ho hk hn).parts :=
  Finset.val_le_iff.mpr (tailSet_contains_fixed _)

theorem smallPartition_nodup {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ smallExceptional)
    (hn : 1085 ≤ n) : (smallPartition p ho hk hn).parts.Nodup :=
  (tailSet n (halfFun p rfl)).nodup

end TriplePartition




open Multiset
namespace TriplePartition

def P3 (s : Multiset ℕ) := (s.powersetCard 3).map Multiset.prod

lemma P3_cons (x : ℕ) (s : Multiset ℕ) :
    P3 (x ::ₘ s) = P3 s + (s.powersetCard 2).map (fun t => x * t.prod) := by
  simp [P3, Multiset.map_map, Function.comp_def, add_comm]

lemma residual (C R : Multiset ℕ) (hC : ∀ x ∈ C, 0 < x)
    (hR : ∀ x ∈ R, 0 < x) (htwo : Multiset.replicate 2 1 ≤ C) :
    ∃ U : Multiset ℕ, P3 (R+C) = P3 C + U ∧
      (∀ x ∈ R, x ∈ U) ∧ (∀ y ∈ U, ∃ x ∈ R, x ≤ y) := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons x R ih =>
    obtain ⟨U, heq, hinc, hlow⟩ := ih (fun y hy => hR y (Multiset.mem_cons_of_mem hy))
    let V := ((R+C).powersetCard 2).map (fun t => x*t.prod)
    have hxV : x ∈ V := by
      apply Multiset.mem_map.mpr
      refine ⟨Multiset.replicate 2 1, Multiset.mem_powersetCard.mpr ⟨htwo.trans (by simp), by simp⟩, by simp⟩
    refine ⟨U+V, ?_, ?_, ?_⟩
    · rw [Multiset.cons_add, P3_cons, heq, add_assoc]
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact Multiset.mem_add.mpr (Or.inr hxV)
      · exact Multiset.mem_add.mpr (Or.inl (hinc y hy))
    · intro y hy
      rcases Multiset.mem_add.mp hy with hy | hy
      · obtain ⟨z,hz,hzy⟩ := hlow y hy
        exact ⟨z,Multiset.mem_cons_of_mem hz,hzy⟩
      · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hy
        refine ⟨x, Multiset.mem_cons_self _ _, ?_⟩
        have hp : 0 < t.prod := Multiset.prod_pos (fun z hz => by
          have hz' := Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hz
          rcases Multiset.mem_add.mp hz' with hz' | hz'
          · exact hR z (Multiset.mem_cons_of_mem hz')
          · exact hC z hz')
        exact Nat.le_mul_of_pos_right x hp

theorem reconstruct (P Q : Multiset ℕ) (hP : ∀ x ∈ P, 0 < x)
    (hQ : ∀ x ∈ Q, 0 < x)
    (hP2 : Multiset.replicate 2 1 ≤ P) (hQ2 : Multiset.replicate 2 1 ≤ Q)
    (h : P3 P = P3 Q) : P=Q := by
  let C := P ∩ Q
  let R := P-Q
  let S := Q-P
  have hC : ∀ x ∈ C, 0 < x := fun x hx => hP x (Multiset.mem_of_le Multiset.inter_le_left hx)
  have hp : R+C=P := Multiset.sub_add_inter P Q
  have hq : S+C=Q := by simpa [C,R,S,Multiset.inter_comm] using Multiset.sub_add_inter Q P
  have hr : ∀ x ∈ R, 0<x := fun x hx => hP x (Multiset.mem_of_le (Multiset.sub_le_self P Q) hx)
  have hs : ∀ x ∈ S, 0<x := fun x hx => hQ x (Multiset.mem_of_le (Multiset.sub_le_self Q P) hx)
  have htwo : Multiset.replicate 2 1 ≤ C := Multiset.le_inter hP2 hQ2
  obtain ⟨U, hu, hui, hul⟩ := residual C R hC hr htwo
  obtain ⟨V, hv, hvi, hvl⟩ := residual C S hC hs htwo
  have he : U=V := by
    have h' : P3 C+U=P3 C+V := by rw [←hu, ←hv, hp, hq]; exact h
    exact add_left_cancel h'
  have hd : ∀ x ∈ R, x ∉ S := by
    intro x hx hy
    have hx' := Multiset.mem_sub.mp hx
    have hy' := Multiset.mem_sub.mp hy
    omega
  have hr0 : ∀ x : ℕ, x ∉ R := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx
      have hxV : x ∈ V := he ▸ hui x hx
      obtain ⟨y,hy,hyx⟩ := hvl x hxV
      have hyne : y ≠ x := fun e => hd x hx (e ▸ hy)
      have hlt : y < x := lt_of_le_of_ne hyx hyne
      have hyU : y ∈ U := he.symm ▸ hvi y hy
      obtain ⟨z,hz,hzy⟩ := hul y hyU
      exact ih z (lt_of_le_of_lt hzy hlt) hz
  have hs0 : ∀ x : ℕ, x ∉ S := by
    intro x hx
    obtain ⟨z,hz,_⟩ := hul x (he.symm ▸ hvi x hx)
    exact hr0 z hz
  have hR0 : R=0 := Multiset.eq_zero_iff_forall_notMem.mpr hr0
  have hS0 : S=0 := Multiset.eq_zero_iff_forall_notMem.mpr hs0
  rw [hR0, zero_add] at hp
  rw [hS0, zero_add] at hq
  exact hp.symm.trans hq

theorem collision_of_fixed (P : Multiset ℕ)
    (h : ({1,2,3,4,6} : Multiset ℕ) ≤ P) : ¬ (P3 P).Nodup := by
  intro hn
  have h1 : ({1,2,6} : Multiset ℕ) ∈ P.powersetCard 3 := by
    apply Multiset.mem_powersetCard.mpr
    exact ⟨(show ({1,2,6} : Multiset ℕ) ≤ {1,2,3,4,6} from by decide).trans h, by decide⟩
  have h2 : ({1,3,4} : Multiset ℕ) ∈ P.powersetCard 3 := by
    apply Multiset.mem_powersetCard.mpr
    exact ⟨(show ({1,3,4} : Multiset ℕ) ≤ {1,2,3,4,6} from by decide).trans h, by decide⟩
  have he := Multiset.inj_on_of_nodup_map hn _ h1 _ h2 (by decide)
  exact (by decide : ({1,2,6} : Multiset ℕ) ≠ {1,3,4}) he

theorem euler_cardinality (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card :=
  Nat.Partition.card_odds_eq_card_distincts n

end TriplePartition


noncomputable section
open Multiset
namespace TriplePartition

def Core (x u : ℕ) : Prop := Odd u ∧ ∃ j : ℕ, x = u * 2^j
local instance coreDec (x u : ℕ) : Decidable (Core x u) := Classical.propDecidable _
def mass (M : Multiset ℕ) (u : ℕ) : ℕ := (M.filter fun x => Core x u).sum

lemma core_double (x u : ℕ) : Core (2*x) u ↔ Core x u := by
  constructor
  · rintro ⟨hu,j,hj⟩
    refine ⟨hu, ?_⟩
    cases j with
    | zero => have H := Nat.odd_iff.mp hu; simp at hj; omega
    | succ j =>
      refine ⟨j, ?_⟩
      have H : 2*x = 2*(u*2^j) := by simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hj
      omega
  · rintro ⟨hu,j,rfl⟩
    exact ⟨hu,j+1,by simp [pow_succ,mul_comm,mul_left_comm,mul_assoc]⟩

lemma mass_cons (M : Multiset ℕ) (x u : ℕ) :
    mass (x ::ₘ M) u = (if Core x u then x else 0) + mass M u := by
  by_cases h : Core x u
  · simp [mass,h,Multiset.filter_cons_of_pos]
  · simp [mass,h,Multiset.filter_cons_of_neg]

theorem compress (M : Multiset ℕ) : ∃ N : Multiset ℕ, N.Nodup ∧ N.sum = M.sum ∧
    (∀ u, mass N u = mass M u) ∧ (∀ x ∈ N, ∃ y ∈ M, ∃ j : ℕ, x=y*2^j) := by
  classical
  by_cases h : M.Nodup
  · exact ⟨M,h,rfl,fun _ => rfl,fun x hx => ⟨x,hx,0,by simp⟩⟩
  rw [Multiset.nodup_iff_count_le_one] at h
  push_neg at h
  obtain ⟨a,ha⟩ := h
  have ha1 : a ∈ M := Multiset.count_pos.mp (by omega)
  have ha2 : a ∈ M.erase a := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  let T := (M.erase a).erase a
  have hM : a ::ₘ a ::ₘ T = M := by
    change a ::ₘ a ::ₘ ((M.erase a).erase a) = M
    rw [Multiset.cons_erase ha2, Multiset.cons_erase ha1]
  let M' := (2*a) ::ₘ T
  have hc : M'.card < M.card := by rw [← hM]; simp [M']
  obtain ⟨N,hN,hs,hm,hr⟩ := compress M'
  refine ⟨N,hN,?_,?_,?_⟩
  · have hs0 : M.sum = a + (a + T.sum) := by rw [← hM]; simp
    have hs1 : M'.sum = 2*a + T.sum := by simp [M']
    omega
  · intro u
    have hm0 : mass M u = (if Core a u then a else 0) + ((if Core a u then a else 0) + mass T u) := by rw [← hM, mass_cons,mass_cons]
    have hm1 : mass M' u = (if Core a u then 2*a else 0) + mass T u := by rw [show M' = (2*a) ::ₘ T from rfl, mass_cons]; simp only [core_double]
    rw [hm u,hm0,hm1]
    split_ifs <;> omega
  · intro x hx
    obtain ⟨y,hy,j,hxj⟩ := hr x hx
    rcases Multiset.mem_cons.mp (show y ∈ (2*a)::ₘ T from hy) with hya|hyT
    · refine ⟨a,ha1,j+1,?_⟩
      rw [hxj,hya]
      simp [pow_succ,mul_comm,mul_left_comm,mul_assoc]
    · exact ⟨y,Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (show y ∈ (M.erase a).erase a from hyT)),j,hxj⟩
termination_by M.card
decreasing_by simpa [M',T] using hc

lemma odd_mul_pow_unique (u v : ℕ) (hu : Odd u) (hv : Odd v) (i j : ℕ)
    (h : u*2^i = v*2^j) : u=v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      have H : u=2*(v*2^j) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have Hodd := Nat.odd_iff.mp hu
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have H : 2*(u*2^i)=v := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have Hodd := Nat.odd_iff.mp hv
      omega
    | succ j =>
      have H : 2*(u*2^i)=2*(v*2^j) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      exact ih j (by omega)

lemma core_unique {x u v : ℕ} (h : Core x u) (h' : Core x v) : u=v := by
  obtain ⟨hu,i,hi⟩ := h
  obtain ⟨hv,j,hj⟩ := h'
  exact odd_mul_pow_unique u v hu hv i j (hi.symm.trans hj)

lemma mass_odd (M : Multiset ℕ) (hM : ∀ x∈M, Odd x) (u : ℕ) (hu : Odd u) :
    mass M u = u * M.count u := by
  classical
  unfold mass
  have hf : M.filter (fun x => Core x u) = M.filter (fun x => x=u) := by
    apply Multiset.filter_congr
    intro x hx
    constructor
    · intro H
      exact core_unique (⟨hM x hx,0,by simp⟩ : Core x x) H
    · rintro rfl
      exact ⟨hu,0,by simp⟩
  rw [hf,Multiset.filter_eq',Multiset.sum_replicate,nsmul_eq_mul]
  ac_rfl

lemma mass_recover (M N : Multiset ℕ) (hM : ∀ x∈M, Odd x) (hN : ∀ x∈N, Odd x)
    (h : ∀ u, mass M u = mass N u) : M=N := by
  apply Multiset.ext'
  intro u
  by_cases hu : Odd u
  · have h0 : u ≠ 0 := by have H:=Nat.odd_iff.mp hu; omega
    apply mul_left_cancel₀ h0
    simpa only [mass_odd M hM u hu,mass_odd N hN u hu] using h u
  · have h1 : u ∉ M := fun H => hu (hM u H)
    have h2 : u ∉ N := fun H => hu (hN u H)
    simp [Multiset.count_eq_zero.mpr h1,Multiset.count_eq_zero.mpr h2]

noncomputable def compressed (M : Multiset ℕ) : Multiset ℕ := Classical.choose (compress M)
lemma compressed_spec (M : Multiset ℕ) :
    (compressed M).Nodup ∧ (compressed M).sum = M.sum ∧
    (∀ u, mass (compressed M) u = mass M u) ∧
    (∀ x ∈ compressed M, ∃ y ∈ M, ∃ j : ℕ, x=y*2^j) :=
  Classical.choose_spec (compress M)

structure BigInput (n : ℕ) where
  ones : ℕ
  threes : ℕ
  fives : ℕ
  rest : Multiset ℕ
  hz : ones ≤ 2
  hrest : ∀ x ∈ rest, Odd x ∧ 7 ≤ x
  hcard : ones + threes + fives + rest.card = 486
  hsum : ones + 3*threes + 5*fives + rest.sum = n

def shrunk {n : ℕ} (p : BigInput n) : Multiset ℕ := p.rest.map (·-2)

lemma shrunk_pos {n : ℕ} (p : BigInput n) :
    ∀ x ∈ shrunk p, Odd x ∧ 5 ≤ x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨ho,hy7⟩ := p.hrest y hy
  rw [Nat.odd_iff] at *
  omega

lemma shift_sum (M : Multiset ℕ) (h : ∀ x ∈ M, 2 ≤ x) :
    (M.map (·-2)).sum + 2*M.card = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hM := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

def tag (z : ℕ) : Multiset ℕ :=
  {3*2^(z+1),3*2^(z+2),3*2^(z+3),3*2^(z+4),3*2^(z+5)}

lemma tag_sum (z : ℕ) (h : z ≤ 2) : (tag z).sum = 186*2^z := by
  interval_cases z <;> decide

lemma tag_nodup (z : ℕ) (h : z ≤ 2) : (tag z).Nodup := by
  interval_cases z <;> decide

lemma tag_no_three (z : ℕ) (h : z ≤ 2) : 3 ∉ tag z := by
  interval_cases z <;> decide

lemma tag_core (z : ℕ) : ∀ x ∈ tag z, Core x 3 := by
  intro x hx
  simp [tag] at hx
  rcases hx with h|h|h|h|h <;> refine ⟨by decide, ?_⟩
  · exact ⟨z+1,h⟩
  · exact ⟨z+2,h⟩
  · exact ⟨z+3,h⟩
  · exact ⟨z+4,h⟩
  · exact ⟨z+5,h⟩

lemma tag_pos (z : ℕ) (h : z ≤ 2) : ∀ x ∈ tag z, 0 < x := by
  interval_cases z <;> decide

def bigS {n : ℕ} (p : BigInput n) := compressed (shrunk p)
def padSlack {n : ℕ} (p : BigInput n) := n - ((bigS p).sum+(tag p.ones).sum)
def bigPad {n : ℕ} (p : BigInput n) := compressed (Multiset.replicate (padSlack p) 1)
def bigOut {n : ℕ} (p : BigInput n) := bigS p + tag p.ones + bigPad p

lemma bigS_core {n : ℕ} (p : BigInput n) :
    ∀ x ∈ bigS p, ∃ u : ℕ, 5 ≤ u ∧ Core x u := by
  intro x hx
  obtain ⟨u,hu,j,hj⟩ := (compressed_spec (shrunk p)).2.2.2 x hx
  obtain ⟨ho,h5⟩ := shrunk_pos p u hu
  exact ⟨u,h5,ho,j,hj⟩

lemma bigPad_core {n : ℕ} (p : BigInput n) :
    ∀ x ∈ bigPad p, Core x 1 := by
  intro x hx
  obtain ⟨u,hu,j,hj⟩ := (compressed_spec (Multiset.replicate (padSlack p) 1)).2.2.2 x hx
  have hu1 : u=1 := Multiset.eq_of_mem_replicate hu
  exact ⟨by decide,j,by simpa [hu1] using hj⟩

lemma big_feasible {n : ℕ} (p : BigInput n) :
    (bigS p).sum + (tag p.ones).sum ≤ n := by
  have hs := (compressed_spec (shrunk p)).2.1
  have hshift := shift_sum p.rest (fun x hx => by have h := (p.hrest x hx).2; omega)
  have hcard := p.hcard
  have hsum := p.hsum
  have hz := p.hz
  have htag : (tag p.ones).sum ≤ 744 := by
    have he := tag_sum p.ones hz
    have hc : p.ones=0 ∨ p.ones=1 ∨ p.ones=2 := by omega
    rcases hc with h|h|h <;> rw [h] at he ⊢ <;> norm_num at he ⊢ <;> omega
  change (bigS p).sum = (shrunk p).sum at hs
  change (shrunk p).sum + 2*p.rest.card = p.rest.sum at hshift
  omega

theorem bigOut_sum {n : ℕ} (p : BigInput n) : (bigOut p).sum = n := by
  have hpad : (bigPad p).sum = padSlack p := by
    unfold bigPad
    rw [(compressed_spec (Multiset.replicate (padSlack p) 1)).2.1]
    simp
  unfold bigOut
  rw [Multiset.sum_add, Multiset.sum_add,hpad]
  have hf := big_feasible p
  unfold padSlack
  omega

theorem bigOut_nodup {n : ℕ} (p : BigInput n) : (bigOut p).Nodup := by
  unfold bigOut
  rw [Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨(compressed_spec (shrunk p)).1, tag_nodup p.ones p.hz, ?_⟩,
    (compressed_spec (Multiset.replicate (padSlack p) 1)).1, ?_⟩
  · apply Multiset.disjoint_left.mpr
    intro x hs ht
    obtain ⟨u,hu,hc⟩ := bigS_core p x hs
    have he := core_unique hc (tag_core p.ones x ht)
    omega
  · apply Multiset.disjoint_left.mpr
    intro x hx hp
    rcases Multiset.mem_add.mp hx with hs | ht
    · obtain ⟨u,hu,hc⟩ := bigS_core p x hs
      have he := core_unique hc (bigPad_core p x hp)
      omega
    · have he := core_unique (tag_core p.ones x ht) (bigPad_core p x hp)
      omega

theorem bigOut_no_three {n : ℕ} (p : BigInput n) : 3 ∉ bigOut p := by
  intro h
  have hc : Core 3 3 := ⟨by decide,0,by decide⟩
  rcases Multiset.mem_add.mp h with h | h
  · rcases Multiset.mem_add.mp h with hs | ht
    · obtain ⟨u,hu,hx⟩ := bigS_core p 3 hs
      have he := core_unique hx hc
      omega
    · exact tag_no_three p.ones p.hz ht
  · have he := core_unique (bigPad_core p 3 h) hc
    omega

theorem bigOut_pos {n : ℕ} (p : BigInput n) : ∀ x ∈ bigOut p, 0 < x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h | h
  · rcases Multiset.mem_add.mp h with hs | ht
    · obtain ⟨u,hu,hc⟩ := bigS_core p x hs
      obtain ⟨_,j,hj⟩ := hc
      rw [hj]
      positivity
    · exact tag_pos p.ones p.hz x ht
  · obtain ⟨_,j,hj⟩ := bigPad_core p x h
    rw [hj]
    positivity

def LargeCore (x : ℕ) : Prop := ∃ u : ℕ, 5 ≤ u ∧ Core x u
local instance (x : ℕ) : Decidable (LargeCore x) := Classical.propDecidable _

lemma filter_tag {n : ℕ} (p : BigInput n) :
    (bigOut p).filter (fun x => Core x 3) = tag p.ones := by
  unfold bigOut
  simp only [Multiset.filter_add]
  have hS : (bigS p).filter (fun x => Core x 3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := bigS_core p x hx
    have he := core_unique hc h
    omega
  have hP : (bigPad p).filter (fun x => Core x 3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    have he := core_unique (bigPad_core p x hx) h
    omega
  have hT : (tag p.ones).filter (fun x => Core x 3) = tag p.ones :=
    Multiset.filter_eq_self.mpr (tag_core p.ones)
  rw [hS,hP,hT,zero_add,add_zero]

lemma filter_large {n : ℕ} (p : BigInput n) :
    (bigOut p).filter LargeCore = bigS p := by
  unfold bigOut
  simp only [Multiset.filter_add]
  have hS : (bigS p).filter LargeCore = bigS p :=
    Multiset.filter_eq_self.mpr (bigS_core p)
  have hP : (bigPad p).filter LargeCore = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := h
    have he := core_unique hc (bigPad_core p x hx)
    omega
  have hT : (tag p.ones).filter LargeCore = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := h
    have he := core_unique hc (tag_core p.ones x hx)
    omega
  rw [hS,hP,hT,add_zero,add_zero]

theorem bigOut_injective {n : ℕ} (p q : BigInput n)
    (he : bigOut p = bigOut q) : p = q := by
  have htag : tag p.ones = tag q.ones := by
    rw [←filter_tag p, ←filter_tag q, he]
  have hsumtag := congrArg Multiset.sum htag
  rw [tag_sum p.ones p.hz, tag_sum q.ones q.hz] at hsumtag
  have hpz : p.ones=0 ∨ p.ones=1 ∨ p.ones=2 := by have hz:=p.hz; omega
  have hqz : q.ones=0 ∨ q.ones=1 ∨ q.ones=2 := by have hz:=q.hz; omega
  have hz : p.ones=q.ones := by
    rcases hpz with hp|hp|hp <;> rcases hqz with hq|hq|hq <;>
      rw [hp,hq] at hsumtag ⊢ <;> norm_num at *
  have hS : bigS p = bigS q := by rw [←filter_large p, ←filter_large q, he]
  have hm : ∀ u, mass (shrunk p) u = mass (shrunk q) u := by
    intro u
    rw [← (compressed_spec (shrunk p)).2.2.1 u,
      ← (compressed_spec (shrunk q)).2.2.1 u]
    change mass (bigS p) u = mass (bigS q) u
    rw [hS]
  have hsh : shrunk p = shrunk q :=
    mass_recover _ _ (fun x hx => (shrunk_pos p x hx).1)
      (fun x hx => (shrunk_pos q x hx).1) hm
  have hrestp : (shrunk p).map (·+2) = p.rest := by
    unfold shrunk
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' p.rest]
    apply Multiset.map_congr rfl
    intro x hx
    have hd := (p.hrest x hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hrestq : (shrunk q).map (·+2) = q.rest := by
    unfold shrunk
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' q.rest]
    apply Multiset.map_congr rfl
    intro x hx
    have hd := (q.hrest x hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hr : p.rest=q.rest := by rw [←hrestp,←hrestq,hsh]
  have h1 := p.hcard
  have h2 := q.hcard
  have h3 := p.hsum
  have h4 := q.hsum
  rw [hr,hz] at h1 h3
  have ha : p.threes=q.threes := by omega
  have hb : p.fives=q.fives := by omega
  cases p
  cases q
  simp_all

def tripleOutput (M : Multiset ℕ) := (M.powersetCard 3).map Multiset.prod
lemma tag_collision (z : ℕ) (h : z ≤ 2) : ¬ (tripleOutput (tag z)).Nodup := by
  interval_cases z <;> decide +kernel

theorem bigOut_collision {n : ℕ} (p : BigInput n) : ¬ (tripleOutput (bigOut p)).Nodup := by
  intro h
  apply tag_collision p.ones p.hz
  refine Multiset.nodup_of_le ?_ h
  unfold tripleOutput
  apply Multiset.map_le_map
  apply Multiset.powersetCard_mono
  unfold bigOut
  exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)

lemma odd_decompose (M : Multiset ℕ) (hM : ∀ x ∈ M, Odd x) :
    Multiset.replicate (M.count 1) 1 + Multiset.replicate (M.count 3) 3 +
      Multiset.replicate (M.count 5) 5 + M.filter (fun x => 7 ≤ x) = M := by
  apply Multiset.ext'
  intro x
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hmem : x ∈ M
  · have ho := Nat.odd_iff.mp (hM x hmem)
    have hcases : x=1 ∨ x=3 ∨ x=5 ∨ 7≤x := by omega
    rcases hcases with rfl|rfl|rfl|h <;> simp_all <;> omega
  · have hz := Multiset.count_eq_zero.mpr hmem
    by_cases h1 : 1=x <;> by_cases h3 : 3=x <;> by_cases h5 : 5=x <;> by_cases h7 : 7≤x <;>
      simp_all <;> omega

def bigInputOf {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=486) (hz : p.parts.count 1≤2) :
    BigInput n where
  ones := p.parts.count 1
  threes := p.parts.count 3
  fives := p.parts.count 5
  rest := p.parts.filter (fun x => 7≤x)
  hz := hz
  hrest := fun x hx => ⟨ho x (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
  hcard := by
    have he := congrArg Multiset.card (odd_decompose p.parts ho)
    simp only [Multiset.card_add,Multiset.card_replicate] at he
    omega
  hsum := by
    have he := congrArg Multiset.sum (odd_decompose p.parts ho)
    simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at he
    rw [p.parts_sum] at he
    omega

theorem bigInputOf_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x ∈ p.parts, Odd x) (hq : ∀ x ∈ q.parts, Odd x)
    (hpk : p.parts.card=486) (hqk : q.parts.card=486)
    (hpz : p.parts.count 1≤2) (hqz : q.parts.count 1≤2)
    (he : bigInputOf p hp hpk hpz = bigInputOf q hq hqk hqz) : p=q := by
  apply Nat.Partition.ext
  rw [←odd_decompose p.parts hp,←odd_decompose q.parts hq]
  have h1 := congrArg BigInput.ones he
  have h3 := congrArg BigInput.threes he
  have h5 := congrArg BigInput.fives he
  have hr := congrArg BigInput.rest he
  simp only [bigInputOf] at h1 h3 h5 hr
  rw [h1,h3,h5,hr]

def bigPartition {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=486) (hz : p.parts.count 1≤2) :
    Nat.Partition n where
  parts := bigOut (bigInputOf p ho hk hz)
  parts_pos := fun hx => bigOut_pos _ _ hx
  parts_sum := bigOut_sum _

theorem bigPartition_properties {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=486) (hz : p.parts.count 1≤2) :
    (bigPartition p ho hk hz).parts.Nodup ∧ 3 ∉ (bigPartition p ho hk hz).parts ∧
    ¬(tripleOutput (bigPartition p ho hk hz).parts).Nodup :=
  ⟨bigOut_nodup _,bigOut_no_three _,bigOut_collision _⟩

theorem bigPartition_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x ∈ p.parts, Odd x) (hq : ∀ x ∈ q.parts, Odd x)
    (hpk : p.parts.card=486) (hqk : q.parts.card=486)
    (hpz : p.parts.count 1≤2) (hqz : q.parts.count 1≤2)
    (he : bigPartition p hp hpk hpz = bigPartition q hq hqk hqz) : p=q := by
  have hh := congrArg Nat.Partition.parts he
  exact bigInputOf_inj p q hp hq hpk hqk hpz hqz (bigOut_injective _ _ hh)

end TriplePartition





namespace TriplePartition
open Finset

def lossSet (n : ℕ) : Finset (Nat.Partition n) := Finset.univ.filter fun p =>
  (∀ x ∈ p.parts, Odd x) ∧ p.parts.card∈exceptional ∧ p.parts.count 1≤2

def badSet (n : ℕ) : Finset (Nat.Partition n) := Finset.univ.filter fun p =>
  p.parts.Nodup ∧ ¬(P3 p.parts).Nodup

lemma exceptional_small_or_big {k : ℕ} (h : k∈exceptional) :
    k∈smallExceptional ∨ k=486 := by
  simp [exceptional,smallExceptional] at *
  tauto

noncomputable def tailMap {n : ℕ} (hn : 1085≤n) (p : ↥(lossSet n)) : ↥(badSet n) := by
  have hp := (Finset.mem_filter.mp p.property).2
  by_cases hk : p.val.parts.card=486
  · refine ⟨bigPartition p.val hp.1 hk hp.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hb := bigPartition_properties p.val hp.1 hk hp.2.2
    exact ⟨hb.1,hb.2.2⟩
  · have hs := (exceptional_small_or_big hp.2.1).resolve_right hk
    refine ⟨smallPartition p.val hp.1 hs hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨smallPartition_nodup _ _ _ _,collision_of_fixed _ ?_⟩
    have hf := smallPartition_contains_fixed p.val hp.1 hs hn
    exact (show ({1,2,3,4,6}:Multiset ℕ) ≤ fixed.val from by decide).trans hf

theorem tailMap_inj {n : ℕ} (hn : 1085≤n) : Function.Injective (tailMap hn) := by
  intro p q h
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  have hh := congrArg Subtype.val h
  apply Subtype.ext
  by_cases pk : p.val.parts.card=486 <;> by_cases qk : q.val.parts.card=486
  · simp only [tailMap,pk,qk,dif_pos] at hh
    exact bigPartition_inj _ _ hp.1 hq.1 pk qk hp.2.2 hq.2.2 hh
  · have qs := (exceptional_small_or_big hq.2.1).resolve_right qk
    simp only [tailMap,pk,qk,dif_pos,dif_neg] at hh
    have hNo := (bigPartition_properties p.val hp.1 pk hp.2.2).2.1
    have hf := smallPartition_contains_fixed q.val hq.1 qs hn
    have hm : 3 ∈ (smallPartition q.val hq.1 qs hn).parts :=
      Multiset.mem_of_le hf (by decide)
    rw [hh] at hNo
    exact False.elim (hNo hm)
  · have ps := (exceptional_small_or_big hp.2.1).resolve_right pk
    simp only [tailMap,pk,qk,dif_pos,dif_neg] at hh
    have hNo := (bigPartition_properties q.val hq.1 qk hq.2.2).2.1
    have hf := smallPartition_contains_fixed p.val hp.1 ps hn
    have hm : 3 ∈ (smallPartition p.val hp.1 ps hn).parts :=
      Multiset.mem_of_le hf (by decide)
    rw [←hh] at hNo
    exact False.elim (hNo hm)
  · have ps := (exceptional_small_or_big hp.2.1).resolve_right pk
    have qs := (exceptional_small_or_big hq.2.1).resolve_right qk
    simp only [tailMap,pk,qk,dif_neg] at hh
    exact smallPartition_inj _ _ hp.1 hq.1 ps qs hn hh

theorem tail_loss_le_bad (n : ℕ) (hn : 1085≤n) :
    (lossSet n).card ≤ (badSet n).card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (tailMap hn) (tailMap_inj hn)

end TriplePartition
#print axioms TriplePartition.tail_loss_le_bad


namespace TriplePartition
open Multiset Finset

theorem nodup_input_of_long_nodup_output (M : Multiset ℕ) (hcard : 3<M.card)
    (hn : (P3 M).Nodup) : M.Nodup := by
  classical
  by_contra h
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have ha1 : a∈M := Multiset.count_pos.mp (by omega)
  have ha2 : a∈M.erase a := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  let T := (M.erase a).erase a
  have hM : a ::ₘ a ::ₘ T = M := by
    change a ::ₘ a ::ₘ ((M.erase a).erase a) = M
    rw [Multiset.cons_erase ha2,Multiset.cons_erase ha1]
  have hT : 2≤T.card := by rw [←hM] at hcard; simp at hcard; omega
  have hpos : 0<(T.powersetCard 2).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hT
  obtain ⟨U,hU⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have hV : U∈(a::ₘT).powersetCard 2 :=
    Multiset.mem_of_le (Multiset.powersetCard_mono 2 (Multiset.le_cons_self T a)) hU
  let v := a*U.prod
  have h1 : v∈(T.powersetCard 2).map (fun t => a*t.prod) := Multiset.mem_map.mpr ⟨U,hU,rfl⟩
  have h2 : v∈((a::ₘT).powersetCard 2).map (fun t => a*t.prod) := Multiset.mem_map.mpr ⟨U,hV,rfl⟩
  have hc1 := Multiset.count_pos.mpr h1
  have hc2 := Multiset.count_pos.mpr h2
  have hc := Multiset.nodup_iff_count_le_one.mp hn v
  rw [←hM,P3_cons,P3_cons,Multiset.count_add,Multiset.count_add] at hc
  omega

def goodDistinct (n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter (fun p => (P3 p.parts).Nodup)

def nodupImages (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ.image (fun p : Nat.Partition n => P3 p.parts)).filter Multiset.Nodup

def pairDecode {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  let a := p.parts.sort.headD 0
  let b := p.parts.sort[1]?.getD 0
  {a*a*(b-a)}

def goodDecode {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  if p.parts.card=2 then pairDecode p else P3 p.parts

lemma P3_zero_of_short (M : Multiset ℕ) (h : M.card<3) : P3 M=0 := by
  apply Multiset.card_eq_zero.mp
  unfold P3
  rw [Multiset.card_map,Multiset.card_powersetCard,Nat.choose_eq_zero_of_lt h]

lemma P3_triple (a b c : ℕ) : P3 ({a,b,c}:Multiset ℕ) = {a*b*c} := by
  simp [P3,Multiset.powersetCard_cons,Multiset.powersetCard_one,Multiset.map_map,mul_assoc]

lemma image_from_good {n : ℕ} (hn : 0<n) :
    nodupImages n ⊆ (goodDistinct n).image goodDecode := by
  classical
  intro m hm
  obtain ⟨hm',hN⟩ := Finset.mem_filter.mp hm
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm'
  subst m
  by_cases hc : p.parts.card<3
  · let q : Nat.Partition n := ⟨{n},by intro x hx; have hxn : x=n := Multiset.mem_singleton.mp hx; simpa [hxn] using hn,by simp⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · unfold Nat.Partition.distincts
      simp [q]
    · simp [q,P3]
    · rw [P3_zero_of_short p.parts hc]
      simp [goodDecode,q,P3]
  · by_cases hd : p.parts.Nodup
    · refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨?_,hN⟩,?_⟩
      · simp [Nat.Partition.distincts,hd]
      · rw [goodDecode,if_neg (by omega)]
    · have hcard : p.parts.card=3 := by
        by_contra h
        have hl : 3<p.parts.card := by omega
        exact hd (nodup_input_of_long_nodup_output _ hl hN)
      rw [Multiset.nodup_iff_count_le_one] at hd
      push Not at hd
      obtain ⟨a,ha⟩ := hd
      have ha1 : a∈p.parts := Multiset.count_pos.mp (by omega)
      have ha2 : a∈p.parts.erase a := Multiset.count_pos.mp (by rw [Multiset.count_erase_self];omega)
      let T := (p.parts.erase a).erase a
      have hM : a ::ₘ a ::ₘ T = p.parts := by
        change a ::ₘ a ::ₘ ((p.parts.erase a).erase a) = p.parts
        rw [Multiset.cons_erase ha2,Multiset.cons_erase ha1]
      have hT : T.card=1 := by rw [←hM] at hcard; simp at hcard; omega
      obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp hT
      have hparts : p.parts = {a,a,b} := by rw [←hM,hb]; rfl
      have haPos := p.parts_pos ha1
      have hbPos : 0<b := p.parts_pos (by rw [hparts];simp)
      have hsum := p.parts_sum
      rw [hparts] at hsum
      change a+(a+b)=n at hsum
      let q : Nat.Partition n := ⟨{a,a+b}, by
        intro x hx; simp at hx; rcases hx with rfl|rfl <;> omega, by simp; omega⟩
      have hnodup : q.parts.Nodup := by simp [q]; omega
      refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · simp [Nat.Partition.distincts,hnodup]
      · rw [P3_zero_of_short _ (by simp [q])]; simp
      · rw [hparts,P3_triple]
        have hsort : q.parts.sort = [a,a+b] := by
          change (a ::ₘ ({a+b}:Multiset ℕ)).sort (·≤·) = _
          rw [Multiset.sort_cons]
          · simp
          · intro y hy; simp at hy; omega
        rw [goodDecode,if_pos (show q.parts.card=2 from by simp [q]),pairDecode,hsort]
        simp

theorem nodupImages_le_good (n : ℕ) (hn : 0<n) :
    (nodupImages n).card ≤ (goodDistinct n).card :=
  (Finset.card_le_card (image_from_good hn)).trans Finset.card_image_le

theorem good_card (n : ℕ) :
    (goodDistinct n).card + (badSet n).card = (Nat.Partition.distincts n).card := by
  classical
  have he : badSet n = (Nat.Partition.distincts n).filter (fun p => ¬(P3 p.parts).Nodup) := by
    ext p
    simp [badSet,Nat.Partition.distincts,and_comm]
  rw [he]
  unfold goodDistinct
  exact Finset.card_filter_add_card_filter_not _

end TriplePartition
#print axioms TriplePartition.nodup_input_of_long_nodup_output
#print axioms TriplePartition.nodupImages_le_good
#print axioms TriplePartition.good_card

/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Linmiao Xu.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


open Filter
namespace EuclidTriple
lemma e494_bound (m : ℕ) (hm : 14 ≤ m) : 3 * m * (2 ^ m + 1) < 3 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, pow_succ]
    nlinarith [Nat.one_le_two_pow (n := m)]

open Finset in
lemma e494_div_form (n a : ℕ) (h : n ∣ 2 * 3 ^ a) : ∃ e u, e ≤ 1 ∧ u ≤ a ∧ n = 2 ^ e * 3 ^ u := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  rcases (Nat.dvd_prime Nat.prime_two).mp hy with rfl | rfl
  · exact ⟨0, u, by omega, hu, by simp⟩
  · exact ⟨1, u, le_rfl, hu, by simp⟩

open Finset in
lemma e494_v3 (m : ℕ) (hm : 1 ≤ m) (w : ℕ) (hw : 3 ^ w ∣ 2 ^ m + 1) : 3 ^ w ≤ 3 * m := by
  rcases Nat.even_or_odd m with he | ho
  · have h3 : ¬ 3 ∣ 2 ^ m + 1 := by
      obtain ⟨t, rfl⟩ := he
      rw [← two_mul, pow_mul]; norm_num
      intro h; have := Nat.pow_mod 4 t 3; norm_num at this; omega
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp; omega
    · exact absurd ((pow_dvd_pow 3 hw0).trans hw |> fun h => by simpa using h) h3
  · letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv : multiplicity 3 (2 ^ m + 1) = multiplicity 3 3 + multiplicity 3 m := by
      have := Nat.multiplicity_pow_add_pow (p := 3) (x := 2) (y := 1) (by norm_num) (by norm_num)
        (by norm_num) ho
      simpa using this
    have hle : w ≤ multiplicity 3 (2 ^ m + 1) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (multiplicity_dvd_iff_le (by positivity)).mp hw
    rw [hv, Nat.Prime.multiplicity_self] at hle
    have hm3 : 3 ^ multiplicity 3 m ≤ m := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 3 m)
    calc 3 ^ w ≤ 3 ^ (1 + multiplicity 3 m) := Nat.pow_le_pow_right (by norm_num) hle
      _ = 3 * 3 ^ multiplicity 3 m := by rw [pow_add, pow_one]
      _ ≤ 3 * m := by omega

set_option maxRecDepth 100000 in
open Finset in
lemma e494_small : ∀ m ∈ Finset.range 14, ∀ e ∈ Finset.range 2, ∀ u ∈ Finset.range 14,
    1 ≤ m → 2 ^ e * 3 ^ u ≤ 2 ^ m + 1 →
    2 ^ e * 3 ^ u * (2 ^ m + 1 - 2 ^ e * 3 ^ u) = 2 * 3 ^ (m - 1) →
    2 ^ e * 3 ^ u ≤ 6 ∨ 2 ^ e * 3 ^ u = 27 ∨ 2 ^ e * 3 ^ u = 486 := by decide

open Finset in
lemma e494_nt (n m : ℕ) (hm : 1 ≤ m) (h : 3 * n ^ 2 + 2 * 3 ^ m = 3 * n * (2 ^ m + 1)) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 27 ∨ n = 486 := by
  have hnle : n ≤ 2 ^ m + 1 := by
    by_contra hc; push Not at hc
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hc
    have h1 : 3 * n * (2 ^ m + 1) < 3 * n * n :=
      Nat.mul_lt_mul_of_pos_left hc (by omega)
    have h2 : 0 < 2 * 3 ^ m := by positivity
    rw [sq] at h
    nlinarith [h1, h2, h]
  set k := 2 ^ m + 1 - n with hk
  have hnk : n + k = 2 ^ m + 1 := by omega
  have hprod : n * k = 2 * 3 ^ (m - 1) := by
    have h1 : 3 * (n * k) = 3 * (2 * 3 ^ (m - 1)) := by
      have : 3 * n * (2 ^ m + 1) = 3 * n ^ 2 + 3 * (n * k) := by rw [← hnk]; ring
      have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    omega
  obtain ⟨e, u, he, hu, hn⟩ := e494_div_form n (m - 1) ⟨k, hprod.symm⟩
  obtain ⟨e', v, he', hv, hk'⟩ := e494_div_form k (m - 1) ⟨n, by rw [← hprod]; ring⟩
  -- u + v = m - 1
  have huv : u + v = m - 1 := by
    rw [hn, hk'] at hprod
    have : 2 ^ (e + e') * 3 ^ (u + v) = 2 ^ 1 * 3 ^ (m - 1) := by rw [pow_add, pow_add]; linarith
    have h2 := congrArg (multiplicity 3) this
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.multiplicity_mul (by positivity) (by positivity), Nat.multiplicity_mul (by positivity) (by positivity),
      Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow] at h2
    have h0 : ∀ t, multiplicity 3 (2 ^ t) = 0 := fun t =>
      multiplicity_eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
          (Nat.prime_three.dvd_of_dvd_pow hd); omega)
    rw [h0, h0] at h2; omega
  -- bound m
  have hmle : m < 14 := by
    by_contra hc; push Not at hc
    set w := min u v
    have hw : 3 ^ w ∣ 2 ^ m + 1 := by
      rw [← hnk]
      apply dvd_add
      · rw [hn]; exact (pow_dvd_pow 3 (min_le_left u v)).mul_left _
      · rw [hk']; exact (pow_dvd_pow 3 (min_le_right u v)).mul_left _
    have h3w := e494_v3 m hm w hw
    have hmax : 3 ^ (m - 1 - w) ≤ 2 ^ m + 1 := by
      rcases le_total u v with h | h
      · have : m - 1 - w = v := by simp [w, h]; omega
        rw [this, ← hnk]
        have : 3 ^ v ≤ k := by rw [hk']; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      · have : m - 1 - w = u := by simp [w, h]; omega
        rw [this, ← hnk]
        have : 3 ^ u ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
    have hw' : w ≤ m - 1 := by omega
    have : 3 ^ (m - 1) ≤ 3 * m * (2 ^ m + 1) := by
      calc 3 ^ (m - 1) = 3 ^ w * 3 ^ (m - 1 - w) := by rw [← pow_add]; congr 1; omega
        _ ≤ (3 * m) * (2 ^ m + 1) := Nat.mul_le_mul h3w hmax
    have := e494_bound m hc
    omega
  have hu14 : u < 14 := by omega
  have hnle' : 2 ^ e * 3 ^ u ≤ 2 ^ m + 1 := hn ▸ hnle
  have hprod' : 2 ^ e * 3 ^ u * (2 ^ m + 1 - 2 ^ e * 3 ^ u) = 2 * 3 ^ (m - 1) := by
    rw [← hn]; exact hprod
  have := e494_small m (Finset.mem_range.mpr hmle) e (Finset.mem_range.mpr (by omega)) u
    (Finset.mem_range.mpr hu14) hm hnle' hprod'
  rw [← hn] at this
  rcases this with hs | h27 | h486
  · have hu1 : u ≤ 1 := by
      by_contra! h
      have hp : 3 ^ 2 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hn' : 3 ^ u ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by positivity)
      norm_num at hp
      omega
    interval_cases e <;> interval_cases u <;> norm_num at hn <;> omega
  · omega
  · omega



section Indexed
variable {α : Type*} [DecidableEq α]
noncomputable def indexedSumMultiset (A : Finset α) (v : α → ℂ) (k : ℕ) : Multiset ℂ :=
  (A.powersetCard k).val.map fun s => s.sum v
open Finset in
/-- Split the sum of a function of ordered distinct pairs into two unordered-pair copies. -/
lemma e494_offDiag_g (A : Finset α) (g : Finset α → ℂ) :
    ∑ x ∈ A.offDiag, g {x.1, x.2} = 2 * ∑ s ∈ A.powersetCard 2, g s := by
  classical
  have hmaps : ∀ x ∈ A.offDiag, ({x.1, x.2} : Finset α) ∈ A.powersetCard 2 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hx
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair h3⟩
    intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  obtain ⟨hyA, hy2⟩ := Finset.mem_powersetCard.mp hy
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hy2
  have haA : a ∈ A := hyA (by simp)
  have hbA : b ∈ A := hyA (by simp)
  have hfib : A.offDiag.filter (fun x => ({x.1, x.2} : Finset α) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x1, x2⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hne⟩, heq⟩
      have h1 : x1 ∈ ({a, b} : Finset α) := heq ▸ (by simp)
      have h2 : x2 ∈ ({a, b} : Finset α) := heq ▸ (by simp)
      simp at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨haA, hbA, hab⟩, rfl⟩
      · exact ⟨⟨hbA, haA, Ne.symm hab⟩, Finset.pair_comm _ _⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    hfib, Finset.card_pair (by simp [hab]), nsmul_eq_mul]
  norm_num

open Finset in
/-- Double-count `(P, z)` with `|P| = 2` and `z ∉ P` against three-element subsets. -/
lemma e494_pair_point (A : Finset α) (h : Finset α → ℂ) :
    ∑ P ∈ A.powersetCard 2, ∑ z ∈ A \ P, h (insert z P) = 3 * ∑ S ∈ A.powersetCard 3, h S := by
  classical
  have h1 : ∑ S ∈ A.powersetCard 3, ∑ z ∈ S, h S = 3 * ∑ S ∈ A.powersetCard 3, h S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]; norm_num
  rw [← h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, z⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
    obtain ⟨⟨hPA, hP2⟩, hzA, hzP⟩ := hx
    refine ⟨⟨Finset.insert_subset hzA hPA, by rw [Finset.card_insert_of_notMem hzP, hP2]⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨S, z⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
    obtain ⟨⟨hSA, hS3⟩, hzS⟩ := hx
    refine ⟨⟨(Finset.erase_subset _ _).trans hSA, by rw [Finset.card_erase_of_mem hzS, hS3]⟩,
      hSA hzS, Finset.notMem_erase _ _⟩
  · rintro ⟨P, z⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at hx
    simp [Finset.erase_insert hx.2.2]
  · rintro ⟨S, z⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp [Finset.insert_erase hx.2]
  · rintro ⟨P, z⟩ hx
    rfl

open Finset in
/-- Interchange the two coordinates in sums over ordered distinct pairs. -/
lemma e494_swap (A : Finset α) (f : α → α → ℂ) :
    ∑ x ∈ A.offDiag, f x.2 x.1 = ∑ x ∈ A.offDiag, f x.1 x.2 := by
  refine Finset.sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_offDiag] at hx ⊢; exact ⟨hx.2.1, hx.1, Ne.symm hx.2.2⟩
  · intro x hx; simp only [Finset.mem_offDiag] at hx ⊢; exact ⟨hx.2.1, hx.1, Ne.symm hx.2.2⟩
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; rfl

open Finset in
/-- Expand the cube-sum decomposition used for the three-sum argument. -/
lemma e494_C1 (A : Finset α) (v : α → ℂ) (m : ℕ) :
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (v x + v y + v z) ^ m =
      6 * ∑ S ∈ A.powersetCard 3, (∑ x ∈ S, v x) ^ m +
      3 * ∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m - 2 * 3 ^ m * ∑ x ∈ A, v x ^ m := by
  classical
  set G : α × α → ℂ := fun p => ∑ z ∈ A, (v p.1 + v p.2 + v z) ^ m
  have hsplitA : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (v x + v y + v z) ^ m = ∑ p ∈ A ×ˢ A, G p := by
    rw [Finset.sum_product]
  have hdiagG : ∑ p ∈ A.diag, G p = ∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m := by
    rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [G, Function.Embedding.coeFn_mk, Function.diag]
    refine Finset.sum_congr rfl (fun z _ => by ring_nf)
  have hoff : ∀ p ∈ A.offDiag, G p = ∑ z ∈ A \ {p.1, p.2}, (v p.1 + v p.2 + v z) ^ m +
      ((2 * v p.1 + v p.2) ^ m + (2 * v p.2 + v p.1) ^ m) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    have hsub : ({p.1, p.2} : Finset α) ⊆ A := by
      intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
    simp only [G]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair h3]
    congr 1; congr 1 <;> ring
  have hpartT : ∑ p ∈ A.offDiag, ∑ z ∈ A \ {p.1, p.2}, (v p.1 + v p.2 + v z) ^ m =
      6 * ∑ S ∈ A.powersetCard 3, (∑ x ∈ S, v x) ^ m := by
    have := e494_offDiag_g A (fun P => ∑ z ∈ A \ P, ((∑ w ∈ P, v w) + v z) ^ m)
    have hcongr : ∑ p ∈ A.offDiag, ∑ z ∈ A \ {p.1, p.2}, (v p.1 + v p.2 + v z) ^ m =
        ∑ x ∈ A.offDiag, (fun P => ∑ z ∈ A \ P, ((∑ w ∈ P, v w) + v z) ^ m) {x.1, x.2} := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      obtain ⟨-, -, h3⟩ := Finset.mem_offDiag.mp hp
      simp only [Finset.sum_pair h3]
    rw [hcongr, this]
    have h2 := e494_pair_point A (fun S => (∑ x ∈ S, v x) ^ m)
    have hcongr2 : ∑ s ∈ A.powersetCard 2, (fun P => ∑ z ∈ A \ P, ((∑ w ∈ P, v w) + v z) ^ m) s =
        ∑ P ∈ A.powersetCard 2, ∑ z ∈ A \ P, (fun S => (∑ x ∈ S, v x) ^ m) (insert z P) := by
      refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun z hz => ?_))
      have hzP : z ∉ P := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.sum_insert hzP]; ring_nf
    rw [hcongr2, h2]; ring
  have hswap : ∑ p ∈ A.offDiag, (2 * v p.2 + v p.1) ^ m = ∑ p ∈ A.offDiag, (2 * v p.1 + v p.2) ^ m :=
    e494_swap A (fun a b => (2 * v a + v b) ^ m)
  have hoff2 : ∑ p ∈ A.offDiag, (2 * v p.1 + v p.2) ^ m =
      ∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m - 3 ^ m * ∑ x ∈ A, v x ^ m := by
    have hfull : ∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m = ∑ p ∈ A ×ˢ A, (2 * v p.1 + v p.2) ^ m := by
      rw [Finset.sum_product]
    have hd : ∑ p ∈ A.diag, (2 * v p.1 + v p.2) ^ m = 3 ^ m * ∑ x ∈ A, v x ^ m := by
      rw [Finset.diag, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Function.Embedding.coeFn_mk, Function.diag]; ring
    rw [hfull, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag A), hd]
    ring
  rw [hsplitA, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag A),
    hdiagG, Finset.sum_congr rfl hoff, Finset.sum_add_distrib, hpartT, Finset.sum_add_distrib,
    hswap, hoff2]
  ring

open Finset in
/-- Expand a weighted two-variable power sum. -/
lemma e494_G2 (A : Finset α) (v : α → ℂ) (a b : ℂ) (j : ℕ) :
    ∑ x ∈ A, ∑ y ∈ A, (a * v x + b * v y) ^ j =
      ∑ l ∈ range (j + 1), (j.choose l : ℂ) * a ^ l * b ^ (j - l) *
        (∑ x ∈ A, v x ^ l) * (∑ x ∈ A, v x ^ (j - l)) := by
  simp_rw [add_pow]
  calc ∑ x ∈ A, ∑ y ∈ A, ∑ l ∈ range (j + 1), (a * v x) ^ l * (b * v y) ^ (j - l) * (j.choose l : ℂ)
      = ∑ l ∈ range (j + 1), ∑ x ∈ A, ∑ y ∈ A, (a * v x) ^ l * (b * v y) ^ (j - l) * (j.choose l : ℂ) := by
        exact (Finset.sum_congr rfl (fun x _ => Finset.sum_comm)).trans Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        calc ∑ x ∈ A, ∑ y ∈ A, (a * v x) ^ l * (b * v y) ^ (j - l) * (j.choose l : ℂ)
            = ∑ x ∈ A, ∑ y ∈ A, ((j.choose l : ℂ) * a ^ l * b ^ (j - l)) * (v x ^ l * v y ^ (j - l)) :=
              Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
          _ = ((j.choose l : ℂ) * a ^ l * b ^ (j - l)) * ((∑ x ∈ A, v x ^ l) * ∑ y ∈ A, v y ^ (j - l)) := by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.mul_sum]
          _ = _ := by ring

open Finset in
/-- Equal lower-order power sums determine weighted two-variable power sums. -/
lemma e494_G2_eq (A B : Finset α) (v : α → ℂ) (a b : ℂ) (j : ℕ)
    (hp : ∀ i ≤ j, ∑ x ∈ A, v x ^ i = ∑ x ∈ B, v x ^ i) :
    ∑ x ∈ A, ∑ y ∈ A, (a * v x + b * v y) ^ j = ∑ x ∈ B, ∑ y ∈ B, (a * v x + b * v y) ^ j := by
  rw [e494_G2, e494_G2]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' := Finset.mem_range.mp hl
  rw [hp l (by omega), hp (j - l) (by omega)]

open Finset in
/-- Isolate the leading power-sum contribution of a weighted two-variable sum. -/
lemma e494_G2_diff (A B : Finset α) (v : α → ℂ) (a b : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ i < m, ∑ x ∈ A, v x ^ i = ∑ x ∈ B, v x ^ i) :
    ∑ x ∈ A, ∑ y ∈ A, (a * v x + b * v y) ^ m - ∑ x ∈ B, ∑ y ∈ B, (a * v x + b * v y) ^ m =
      (a ^ m + b ^ m) * (∑ x ∈ A, v x ^ 0) * ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) := by
  rw [e494_G2, e494_G2, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add 0 m (by omega)]
  · have h0 := hp 0 (by omega)
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, one_mul, mul_one] at h0 ⊢
    rw [← h0]; ring
  · intro c hc hne
    have hc' := Finset.mem_range.mp hc
    rw [hp c (by omega), hp (m - c) (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

open Finset in
/-- Expand a three-variable power sum. -/
lemma e494_G3 (A : Finset α) (v : α → ℂ) (m : ℕ) :
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (v x + v y + v z) ^ m =
      ∑ l ∈ range (m + 1), (m.choose l : ℂ) * (∑ x ∈ A, v x ^ l) *
        ∑ y ∈ A, ∑ z ∈ A, (1 * v y + 1 * v z) ^ (m - l) := by
  have : ∀ x y z : ℂ, (x + y + z) ^ m =
      ∑ l ∈ range (m + 1), x ^ l * (1 * y + 1 * z) ^ (m - l) * (m.choose l : ℂ) := by
    intro x y z; rw [add_assoc, add_pow]; simp
  simp_rw [this]
  rw [show (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ l ∈ range (m + 1),
      v x ^ l * (1 * v y + 1 * v z) ^ (m - l) * (m.choose l : ℂ)) =
      ∑ l ∈ range (m + 1), ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
      v x ^ l * (1 * v y + 1 * v z) ^ (m - l) * (m.choose l : ℂ) by
    exact (Finset.sum_congr rfl (fun x _ =>
      (Finset.sum_congr rfl (fun y _ => Finset.sum_comm)).trans Finset.sum_comm)).trans
      Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  calc ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, v x ^ l * (1 * v y + 1 * v z) ^ (m - l) * (m.choose l : ℂ)
      = ∑ x ∈ A, ((m.choose l : ℂ) * v x ^ l) * ∑ y ∈ A, ∑ z ∈ A, (1 * v y + 1 * v z) ^ (m - l) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by ring)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

open Finset in
/-- Isolate the leading power-sum contribution of a three-variable sum. -/
lemma e494_G3_diff (A B : Finset α) (v : α → ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ i < m, ∑ x ∈ A, v x ^ i = ∑ x ∈ B, v x ^ i) :
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (v x + v y + v z) ^ m - ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, (v x + v y + v z) ^ m =
      3 * (∑ x ∈ A, v x ^ 0) ^ 2 * ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) := by
  rw [e494_G3, e494_G3, ← Finset.sum_sub_distrib]
  have h0 := hp 0 (by omega)
  have hQ0 : ∀ C : Finset α, ∑ y ∈ C, ∑ z ∈ C, (1 * v y + 1 * v z) ^ 0 = (∑ x ∈ C, v x ^ 0) ^ 2 := by
    intro C; simp [sq]
  rw [Finset.sum_eq_add 0 m (by omega)]
  · have hd := e494_G2_diff A B v 1 1 m hm hp
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.cast_one,
      hQ0]
    have : ∑ y ∈ A, ∑ z ∈ A, (1 * v y + 1 * v z) ^ m =
        ∑ y ∈ B, ∑ z ∈ B, (1 * v y + 1 * v z) ^ m + 2 * (∑ x ∈ A, v x ^ 0) *
          ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) := by
      rw [← sub_eq_iff_eq_add', hd]; ring
    rw [this, ← h0]; ring
  · intro c hc hne
    have hc' := Finset.mem_range.mp hc
    rw [hp c (by omega), e494_G2_eq A B v 1 1 (m - c) (fun i hi => hp i (by omega))]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

open Finset in
/-- Equal three-sum multisets determine all power sums outside the exceptional cardinalities. -/
lemma e494_psum_eq3 (A B : Finset α) (v : α → ℂ) (n : ℕ) (hA : A.card = n) (hB : B.card = n)
    (hn1 : n ≠ 1) (hn2 : n ≠ 2) (hn3 : n ≠ 3) (hn6 : n ≠ 6) (h27 : n ≠ 27) (h486 : n ≠ 486) (h : indexedSumMultiset A v 3 = indexedSumMultiset B v 3) :
    ∀ m, ∑ x ∈ A, v x ^ m = ∑ x ∈ B, v x ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hA, hB]
    · have hT : ∑ s ∈ A.powersetCard 3, (∑ x ∈ s, v x) ^ m = ∑ s ∈ B.powersetCard 3, (∑ x ∈ s, v x) ^ m := by
        have hTA : ∑ s ∈ A.powersetCard 3, (∑ x ∈ s, v x) ^ m = ((indexedSumMultiset A v 3).map (· ^ m)).sum := by
          unfold indexedSumMultiset; rw [Multiset.map_map]; rfl
        have hTB : ∑ s ∈ B.powersetCard 3, (∑ x ∈ s, v x) ^ m = ((indexedSumMultiset B v 3).map (· ^ m)).sum := by
          unfold indexedSumMultiset; rw [Multiset.map_map]; rfl
        rw [hTA, hTB, h]
      have hp : ∀ i < m, ∑ x ∈ A, v x ^ i = ∑ x ∈ B, v x ^ i := fun i hi => ih i hi
      have hCA := e494_C1 A v m
      have hCB := e494_C1 B v m
      have hG2 := e494_G2_diff A B v 2 1 m hm hp
      have hG3 := e494_G3_diff A B v m hm hp
      have hn0 : ∑ x ∈ A, v x ^ 0 = (n : ℂ) := by simp [hA]
      have hG2' : ∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m - ∑ x ∈ B, ∑ y ∈ B, (2 * v x + v y) ^ m =
          (2 ^ m + 1) * n * ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) := by
        have := hG2
        simp only [one_mul, one_pow] at this
        rw [hn0] at this
        exact this
      rw [hn0] at hG3
      have key : ((3 : ℂ) * n ^ 2 + 2 * 3 ^ m - 3 * n * (2 ^ m + 1)) *
          ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) = 0 := by
        have e1 : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (v x + v y + v z) ^ m - ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, (v x + v y + v z) ^ m
            = 3 * (∑ x ∈ A, ∑ y ∈ A, (2 * v x + v y) ^ m - ∑ x ∈ B, ∑ y ∈ B, (2 * v x + v y) ^ m)
              - 2 * 3 ^ m * ((∑ x ∈ A, v x ^ m) - ∑ x ∈ B, v x ^ m) := by
          rw [hCA, hCB, hT]; ring
        rw [hG3, hG2'] at e1
        linear_combination e1
      have hc : ((3 : ℂ) * n ^ 2 + 2 * 3 ^ m - 3 * n * (2 ^ m + 1)) ≠ 0 := by
        intro h0
        have h1 : ((3 * n ^ 2 + 2 * 3 ^ m : ℕ) : ℂ) = ((3 * n * (2 ^ m + 1) : ℕ) : ℂ) := by
          push_cast; linear_combination h0
        have h2 : 3 * n ^ 2 + 2 * 3 ^ m = 3 * n * (2 ^ m + 1) := by exact_mod_cast h1
        rcases e494_nt n m hm h2 with h | h | h | h | h | h <;> omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hc)



open Finset in
/-- Newton's identities evaluated at the elements of a finset. -/
lemma e494_newton (A : Finset α) (v : α → ℂ) (k : ℕ) :
    (k : ℂ) * (A.val.map v).esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * (A.val.map v).esymm a.1 * ∑ x ∈ A, v x ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval (fun x : A => v x)) (MvPolynomial.mul_esymm_eq_sum A ℂ k)
  have hval : (Finset.univ : Finset A).val.map (fun x : A => v x) = A.val.map v := by
    change (Finset.univ : Finset A).val.map (v ∘ (fun x : A => (x : α))) = A.val.map v
    rw [← Multiset.map_map, Finset.univ_eq_attach, Finset.attach_val]
    change (A.val.attach.map Subtype.val).map v = A.val.map v
    rw [Multiset.attach_map_val]
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hval] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  exact Finset.sum_coe_sort A (fun x => v x ^ a.2)

open Finset in
/-- Equal power sums give equal elementary symmetric functions. -/
lemma e494_esymm_eq (A B : Finset α) (v : α → ℂ) (hp : ∀ m, ∑ x ∈ A, v x ^ m = ∑ x ∈ B, v x ^ m) :
    ∀ k, (A.val.map v).esymm k = (B.val.map v).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Multiset.esymm]
    · have hA := e494_newton A v k
      have hB := e494_newton B v k
      have hrhs : ∑ a ∈ antidiagonal k with a.1 < k, (-1 : ℂ) ^ a.1 * (A.val.map v).esymm a.1 * ∑ x ∈ A, v x ^ a.2
          = ∑ a ∈ antidiagonal k with a.1 < k, (-1 : ℂ) ^ a.1 * (B.val.map v).esymm a.1 * ∑ x ∈ B, v x ^ a.2 := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mem_filter] at ha
        rw [ih a.1 ha.2, hp a.2]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      apply mul_left_cancel₀ hk0
      rw [hA, hB, hrhs]

open Finset in
/-- The same cardinality and elementary symmetric functions imply equal finsets. -/
lemma e494_eq_of_esymm (A B : Finset α) (v : α → ℂ) (hc : A.card = B.card)
    (he : ∀ k, (A.val.map v).esymm k = (B.val.map v).esymm k) : A.val.map v = B.val.map v := by
  have hpoly : ((A.val.map v).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((B.val.map v).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    have : Multiset.card (A.val.map v) = Multiset.card (B.val.map v) := by simpa using hc
    rw [this]
    simp only [he]
  have := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact this


open Finset in
lemma indexed_reconstruct (A B : Finset α) (v : α → ℂ) (n : ℕ) (hA : A.card = n) (hB : B.card = n)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) (h6 : n ≠ 6) (h27 : n ≠ 27) (h486 : n ≠ 486)
    (h : indexedSumMultiset A v 3 = indexedSumMultiset B v 3) : A.val.map v = B.val.map v := by
  apply e494_eq_of_esymm A B v (hA.trans hB.symm)
  apply e494_esymm_eq A B v
  exact e494_psum_eq3 A B v n hA hB h1 h2 h3 h6 h27 h486 h

end Indexed

open Finset in
lemma tagTriples (M : Multiset ℂ) :
    (M.powersetCard 3).map Multiset.sum = indexedSumMultiset M.toEnumFinset Prod.fst 3 := by
  classical
  unfold indexedSumMultiset
  conv_lhs => rw [← M.map_toEnumFinset_fst, Multiset.powersetCard_map, ← Finset.map_val_val_powersetCard]
  simp only [Multiset.map_map, Function.comp_apply, Finset.sum_map_val]
  rfl

lemma multiset_reconstruct (P Q : Multiset ℂ) (n : ℕ) (hA : P.card = n) (hB : Q.card = n)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) (h6 : n ≠ 6) (h27 : n ≠ 27) (h486 : n ≠ 486)
    (h : (P.powersetCard 3).map Multiset.sum = (Q.powersetCard 3).map Multiset.sum) : P = Q := by
  classical
  have h' : indexedSumMultiset P.toEnumFinset Prod.fst 3 = indexedSumMultiset Q.toEnumFinset Prod.fst 3 := by
    rw [← tagTriples, ← tagTriples]; exact h
  simpa using indexed_reconstruct P.toEnumFinset Q.toEnumFinset Prod.fst n (by simpa using hA) (by simpa using hB)
    h1 h2 h3 h6 h27 h486 h'

#print axioms multiset_reconstruct

private noncomputable def logC (x : ℕ) : ℂ := (Real.log (x : ℝ) : ℂ)

private lemma logC_prod (M : Multiset ℕ) (h : ∀ x ∈ M, 0 < x) :
    logC M.prod = (M.map logC).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [logC]
  | cons x M ih =>
    have hx : 0 < x := h x (Multiset.mem_cons_self _ _)
    have ht : ∀ y ∈ M, 0 < y := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hp : 0 < M.prod := Multiset.prod_pos ht
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih ht]
    unfold logC
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hp.ne'), Complex.ofReal_add]

private lemma triple_log (M : Multiset ℕ) (h : ∀ x ∈ M, 0 < x) :
    ((M.powersetCard 3).map Multiset.prod).map logC =
      ((M.map logC).powersetCard 3).map Multiset.sum := by
  rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro S hS
  exact logC_prod S (fun x hx => h x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hS).1 hx))

private lemma logC_inj {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : logC x = logC y) : x = y := by
  have h' : Real.log (x : ℝ) = Real.log (y : ℝ) := Complex.ofReal_injective h
  have h'' : (x : ℝ) = y := by
    rw [← Real.exp_log (show (0 : ℝ) < x by exact_mod_cast hx), ← Real.exp_log (show (0 : ℝ) < y by exact_mod_cast hy), h']
  exact_mod_cast h''

theorem product_reconstruct (P Q : Multiset ℕ) (n : ℕ)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (hA : P.card = n) (hB : Q.card = n)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) (h6 : n ≠ 6) (h27 : n ≠ 27) (h486 : n ≠ 486)
    (h : (P.powersetCard 3).map Multiset.prod = (Q.powersetCard 3).map Multiset.prod) : P = Q := by
  have hlog : P.map logC = Q.map logC := by
    apply multiset_reconstruct _ _ n (by simpa using hA) (by simpa using hB) h1 h2 h3 h6 h27 h486
    rw [← triple_log P hP, ← triple_log Q hQ, h]
  classical
  apply Multiset.ext.mpr
  intro x
  by_cases hx : 0 < x
  · have hcount (M : Multiset ℕ) (hM : ∀ y ∈ M, 0 < y) :
        (M.map logC).count (logC x) = M.count x := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons y M ih =>
        have hy : 0 < y := hM y (Multiset.mem_cons_self _ _)
        have ht : ∀ z ∈ M, 0 < z := fun z hz => hM z (Multiset.mem_cons_of_mem hz)
        rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih ht]
        by_cases he : x = y
        · subst y; simp
        · have hne : logC x ≠ logC y := fun h => he (logC_inj hx hy h)
          simp [he, hne, Ne.symm he, Ne.symm hne]
    rw [←hcount P hP, hlog, hcount Q hQ]
  · have hP0 : x ∉ P := fun h => hx (hP x h)
    have hQ0 : x ∉ Q := fun h => hx (hQ x h)
    simp [Multiset.count_eq_zero.mpr hP0, Multiset.count_eq_zero.mpr hQ0]

#print axioms product_reconstruct
end EuclidTriple

namespace TriplePartition
open Multiset Finset

lemma replicate_three_iff_one (M : Multiset ℕ) :
    (1 : ℕ) ∈ P3 M ↔ Multiset.replicate 3 1 ≤ M := by
  constructor
  · intro h
    obtain ⟨T,hT,hprod⟩ := Multiset.mem_map.mp h
    obtain ⟨hle,hcard⟩ := Multiset.mem_powersetCard.mp hT
    have he : T = Multiset.replicate 3 1 := Multiset.eq_replicate.mpr ⟨hcard,fun x hx => by
      have hv := Multiset.dvd_prod hx
      rw [hprod] at hv
      exact Nat.dvd_one.mp hv⟩
    rwa [he] at hle
  · intro h
    exact Multiset.mem_map.mpr ⟨Multiset.replicate 3 1,
      Multiset.mem_powersetCard.mpr ⟨h,by simp⟩,by simp⟩

lemma odd_multiset_prod (M : Multiset ℕ) (h : ∀ x∈M, Odd x) : Odd M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))

lemma P3_odd (M : Multiset ℕ) (hM : ∀ x∈M, Odd x) : ∀ x∈P3 M, Odd x := by
  intro x hx
  obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp hx
  exact odd_multiset_prod T (fun y hy => hM y (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hT).1 hy))

lemma choose_three_lt {a b : ℕ} (ha : 3≤a) (hab : a<b) : a.choose 3 < b.choose 3 := by
  have hstep : a.choose 3 < (a+1).choose 3 := by
    rw [show (a+1).choose 3 = a.choose 2 + a.choose 3 from Nat.choose_succ_succ' a 2]
    have hpos : 0<a.choose 2 := Nat.choose_pos (by omega)
    omega
  exact lt_of_lt_of_le hstep (Nat.choose_le_choose 3 (by omega))

lemma same_length_if_three {A B : Multiset ℕ} (hA : 3≤A.card)
    (he : P3 A=P3 B) : A.card=B.card := by
  have h := congrArg Multiset.card he
  simp [P3,Multiset.card_powersetCard] at h
  have hB : 3≤B.card := by
    by_contra! hh
    rw [Nat.choose_eq_zero_of_lt hh] at h
    have hpos : 0<A.card.choose 3 := Nat.choose_pos hA
    omega
  rcases lt_trichotomy A.card B.card with hl|heq|hg
  · have := choose_three_lt hA hl; omega
  · exact heq
  · have := choose_three_lt hB hg; omega

def goodOdd (n : ℕ) : Finset (Nat.Partition n) := Nat.Partition.odds n \ lossSet n

def oddImages (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ.image (fun p : Nat.Partition n => P3 p.parts)).filter fun m => ∀ x∈m, Odd x

lemma odd_of_odds {n : ℕ} {p : Nat.Partition n} (h : p∈Nat.Partition.odds n) :
    ∀ x∈p.parts, Odd x := by
  simpa [Nat.Partition.odds,Nat.Partition.restricted,Nat.not_even_iff_odd] using h

lemma loss_subset_odds (n : ℕ) : lossSet n ⊆ Nat.Partition.odds n := by
  intro p hp
  have hh := (Finset.mem_filter.mp hp).2.1
  simpa [Nat.Partition.odds,Nat.Partition.restricted,Nat.not_even_iff_odd] using hh

lemma goodOdd_choice {n : ℕ} {p : Nat.Partition n} (hp : p∈goodOdd n) :
    p.parts.card ∉ exceptional ∨ 3≤p.parts.count 1 := by
  obtain ⟨ho,hl⟩ := Finset.mem_sdiff.mp hp
  by_cases he : p.parts.card ∈ exceptional
  · right
    by_contra! h
    apply hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,odd_of_odds ho,he,by omega⟩
  · exact Or.inl he

theorem odd_inj (n : ℕ) (hn : 0<n) :
    Set.InjOn (fun p : Nat.Partition n => P3 p.parts) (goodOdd n : Set (Nat.Partition n)) := by
  intro p hp q hq he
  change P3 p.parts = P3 q.parts at he
  change p∈goodOdd n at hp
  change q∈goodOdd n at hq
  apply Nat.Partition.ext
  rcases goodOdd_choice hp with hex | hones
  · have hnotzero : p.parts.card≠0 := by
      intro h0
      have hz : p.parts=0 := Multiset.card_eq_zero.mp h0
      have hs := p.parts_sum
      rw [hz] at hs
      simp at hs
      omega
    have h3 : 3≤p.parts.card := by
      by_contra! h
      have hc : p.parts.card=1 ∨ p.parts.card=2 := by omega
      rcases hc with hh|hh <;> rw [hh] at hex <;> exact hex (by decide)
    have hlen := same_length_if_three h3 he
    have hexc : p.parts.card≠1 ∧ p.parts.card≠2 ∧ p.parts.card≠3 ∧
        p.parts.card≠6 ∧ p.parts.card≠27 ∧ p.parts.card≠486 := by
      simpa [exceptional] using hex
    obtain ⟨h1,h2,h3',h6,h27,h486⟩ := hexc
    exact EuclidTriple.product_reconstruct p.parts q.parts p.parts.card
      (fun x hx => p.parts_pos hx) (fun x hx => q.parts_pos hx)
      rfl hlen.symm h1 h2 h3' h6 h27 h486 he
  · have hP3 : Multiset.replicate 3 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hones
    have hQ3 : Multiset.replicate 3 1 ≤ q.parts := by
      apply (replicate_three_iff_one q.parts).mp
      rw [←he]
      exact (replicate_three_iff_one p.parts).mpr hP3
    exact reconstruct _ _ (fun x hx => p.parts_pos hx) (fun x hx => q.parts_pos hx)
      ((Multiset.replicate_le_replicate 1).mpr (by decide : 2≤3) |>.trans hP3)
      ((Multiset.replicate_le_replicate 1).mpr (by decide : 2≤3) |>.trans hQ3) he

theorem goodOdd_le_oddImages (n : ℕ) (hn : 0<n) :
    (goodOdd n).card ≤ (oddImages n).card := by
  classical
  rw [← Finset.card_image_of_injOn (odd_inj n hn)]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,
    P3_odd p.parts (odd_of_odds (Finset.mem_sdiff.mp hp).1)⟩

theorem goodOdd_card (n : ℕ) :
    (goodOdd n).card+(lossSet n).card = (Nat.Partition.odds n).card :=
  Finset.card_sdiff_add_card_eq_card (loss_subset_odds n)

theorem infinite_tail_solution (n : ℕ) (hn : 1085≤n) :
    (nodupImages n).card ≤ (oddImages n).card := by
  have hpos : 0<n := by omega
  have h1 := nodupImages_le_good n hpos
  have h2 := good_card n
  have h3 := goodOdd_le_oddImages n hpos
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  have h6 := tail_loss_le_bad n hn
  omega

end TriplePartition
#print axioms TriplePartition.infinite_tail_solution

namespace Arxiv.«2408.13346»

def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

lemma exact_oddCount (n : ℕ) : oddCount 3 n = (TriplePartition.oddImages n).card := by
  unfold oddCount
  rw [← Set.ncard_coe_finset (TriplePartition.oddImages n)]
  congr 1
  ext m
  simp [TriplePartition.oddImages,TriplePartition.P3,pre]

lemma exact_distinctCount (n : ℕ) : distinctCount 3 n = (TriplePartition.nodupImages n).card := by
  unfold distinctCount
  rw [← Set.ncard_coe_finset (TriplePartition.nodupImages n)]
  congr 1
  ext m
  simp [TriplePartition.nodupImages,TriplePartition.P3,pre]

theorem oddCount_three_ge_distinctCount_three_tail (n : ℕ) (hn : 1085 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  rw [exact_oddCount,exact_distinctCount]
  exact TriplePartition.infinite_tail_solution n hn

end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three_tail

namespace TriplePartition
open Multiset Finset
noncomputable section
local instance midCoreDec (x u : ℕ) : Decidable (Core x u) := Classical.propDecidable _
local instance midLargeDec (x : ℕ) : Decidable (LargeCore x) := Classical.propDecidable _
def bits (a : ℕ) : Multiset ℕ := (({1,2,4,8} : Finset ℕ).filter fun d => (a/d)%2=1).val
lemma bits_sum (a : ℕ) (h : a<16) : (bits a).sum=a := by interval_cases a <;> decide
lemma bits_nodup (a : ℕ) : (bits a).Nodup := by unfold bits; exact Finset.nodup _
lemma bits_mem {a x : ℕ} (h : x∈bits a) : x=1 ∨ x=2 ∨ x=4 ∨ x=8 := by
  have hx : x∈ ({1,2,4,8}:Finset ℕ) := (Finset.mem_filter.mp h).1
  simpa using hx

def ticket (r z : ℕ) : ℕ :=
  ([[6,7,13],[6,7,12],[1,7,12],[7,12,13],[3,11,13],[2,10,13],[3,5,9],[3,8,11],
    [7,9,14],[6,10,14],[5,7,9],[4,7,10],[5,10,11],[5,6,10],[5,11,13],[6,7,11]].getD r []).getD z 0

def tagpart (r z : ℕ) : Multiset ℕ := (bits (ticket r z)).map (3*·)
def lowpart (r z : ℕ) : Multiset ℕ := bits ((r+48-3*ticket r z)%16) + tagpart r z

theorem ticket_bound (r z : ℕ) (hr : r<16) (hz : z≤2) : ticket r z ≤14 := by
  interval_cases r <;> interval_cases z <;> decide

theorem ticket_inj (r z w : ℕ) (hr : r<16) (hz : z≤2) (hw : w≤2)
    (h : ticket r z=ticket r w) : z=w := by
  interval_cases r <;> interval_cases z <;> interval_cases w <;> first | rfl | norm_num [ticket] at h

theorem low_collision (r z : ℕ) (hr : r<16) (hz : z≤2) :
    ¬ (P3 (lowpart r z)).Nodup := by
  interval_cases r <;> interval_cases z <;> decide +kernel

theorem low_missing (r z : ℕ) (hr : r<16) (hz : z≤2) :
    ∃ x∈({1,2,3,4,6}:Finset ℕ), x∉lowpart r z := by
  interval_cases r <;> interval_cases z <;> decide +kernel

theorem low_remainder (A z : ℕ) (hA : 52≤A) (hz : z≤2) :
    (A-3*ticket (A%16) z)%16 = ((A%16)+48-3*ticket (A%16) z)%16 := by
  have hb := ticket_bound (A%16) z (Nat.mod_lt _ (by decide)) hz
  omega

structure MidInput (n : ℕ) where
  ones : ℕ
  threes : ℕ
  fives : ℕ
  rest : Multiset ℕ
  hz : ones ≤ 2
  hrest : ∀ x ∈ rest, Odd x ∧ 7 ≤ x
  hcard : ones + threes + fives + rest.card = 27
  hsum : ones + 3*threes + 5*fives + rest.sum = n

def midShrunk {n : ℕ} (p : MidInput n) : Multiset ℕ := p.rest.map (·-2)
lemma midShrunk_pos {n : ℕ} (p : MidInput n) :
    ∀ x ∈ midShrunk p, Odd x ∧ 5 ≤ x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨ho,hy7⟩ := p.hrest y hy
  rw [Nat.odd_iff] at *
  omega
noncomputable def midS {n : ℕ} (p : MidInput n) := compressed (midShrunk p)
noncomputable def midA {n : ℕ} (p : MidInput n) := n - (midS p).sum
noncomputable def midT {n : ℕ} (p : MidInput n) := ticket ((midA p)%16) p.ones
noncomputable def midR {n : ℕ} (p : MidInput n) := (midA p-3*midT p)%16
noncomputable def midH {n : ℕ} (p : MidInput n) :=
  (compressed (Multiset.replicate ((midA p-3*midT p)/16) 1)).map (16*·)
noncomputable def midLow {n : ℕ} (p : MidInput n) := bits (midR p) + (bits (midT p)).map (3*·)
noncomputable def midOut {n : ℕ} (p : MidInput n) := midS p + midLow p + midH p
lemma midA_bound {n : ℕ} (p : MidInput n) : 52 ≤ midA p := by
  have hs := (compressed_spec (midShrunk p)).2.1
  have hshift := shift_sum p.rest (fun x hx => by have h := (p.hrest x hx).2; omega)
  have hcard := p.hcard
  have hsum := p.hsum
  have hz := p.hz
  change (midS p).sum = (midShrunk p).sum at hs
  change (midShrunk p).sum + 2*p.rest.card = p.rest.sum at hshift
  unfold midA
  omega
lemma midT_bound {n : ℕ} (p : MidInput n) : midT p≤14 :=
  ticket_bound _ _ (Nat.mod_lt _ (by decide)) p.hz
lemma midLow_eq {n : ℕ} (p : MidInput n) : midLow p = lowpart ((midA p)%16) p.ones := by
  unfold midLow lowpart tagpart midR midT
  rw [low_remainder _ _ (midA_bound p) p.hz]
lemma midS_core {n : ℕ} (p : MidInput n) : ∀ x∈midS p, LargeCore x := by
  intro x hx
  obtain ⟨u,hu,j,hj⟩ := (compressed_spec (midShrunk p)).2.2.2 x hx
  obtain ⟨ho,h5⟩ := midShrunk_pos p u hu
  exact ⟨u,h5,ho,j,hj⟩
lemma bit_core {a x : ℕ} (h : x∈bits a) : Core x 1 := by
  rcases bits_mem h with rfl|rfl|rfl|rfl
  · exact ⟨by decide,0,by decide⟩
  · exact ⟨by decide,1,by decide⟩
  · exact ⟨by decide,2,by decide⟩
  · exact ⟨by decide,3,by decide⟩
lemma bit3_core {a x : ℕ} (h : x∈(bits a).map (3*·)) : Core x 3 := by
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨_,j,hj⟩ := bit_core hy
  refine ⟨by decide,j,?_⟩
  rw [hj]; ring
lemma midH_core {n : ℕ} (p : MidInput n) (x : ℕ) (h : x∈midH p) : Core x 1 ∧ 16≤x := by
  unfold midH at h
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨u,hu,j,hj⟩ := (compressed_spec (Multiset.replicate ((midA p-3*midT p)/16) 1)).2.2.2 y hy
  have hu1 : u=1 := Multiset.eq_of_mem_replicate hu
  subst u
  refine ⟨⟨by decide,j+4,?_⟩,?_⟩
  · rw [hj,pow_add]; ring
  · rw [hj]; have hpos : 0<(2:ℕ)^j := by positivity
    omega
lemma midLow_core {n : ℕ} (p : MidInput n) (x : ℕ) (h : x∈midLow p) : Core x 1 ∨ Core x 3 := by
  rcases Multiset.mem_add.mp h with h | h
  · exact Or.inl (bit_core h)
  · exact Or.inr (bit3_core h)
lemma mul_sum_map (M : Multiset ℕ) (d : ℕ) : (M.map (d*·)).sum = d*M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih => simp [ih, Nat.mul_add]
lemma midOut_sum {n : ℕ} (p : MidInput n) : (midOut p).sum=n := by
  have hS := midA_bound p
  have hT := midT_bound p
  have hR : midR p <16 := Nat.mod_lt _ (by decide)
  have hh : (midH p).sum = 16*((midA p-3*midT p)/16) := by
    unfold midH
    rw [mul_sum_map, (compressed_spec (Multiset.replicate _ 1)).2.1]
    simp
  have hl : (midLow p).sum = midR p + 3*midT p := by
    unfold midLow
    rw [Multiset.sum_add, mul_sum_map, bits_sum _ hR, bits_sum _ (by omega)]
  unfold midOut
  rw [Multiset.sum_add,Multiset.sum_add,hl,hh]
  unfold midR at *
  unfold midA at *
  omega
lemma midOut_nodup {n : ℕ} (p : MidInput n) : (midOut p).Nodup := by
  have htag : ((bits (midT p)).map (3*·)).Nodup :=
    (bits_nodup _).map (by intro a b h; change 3*a=3*b at h; omega)
  have hlow : (midLow p).Nodup := by
    unfold midLow
    rw [Multiset.nodup_add]
    refine ⟨bits_nodup _,htag,Multiset.disjoint_left.mpr ?_⟩
    intro x hx hy
    have he := core_unique (bit_core hx) (bit3_core hy)
    omega
  have hhigh : (midH p).Nodup := by
    unfold midH
    exact (compressed_spec (Multiset.replicate _ 1)).1.map (by intro a b h; change 16*a=16*b at h; omega)
  unfold midOut
  rw [Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨(compressed_spec (midShrunk p)).1,hlow,Multiset.disjoint_left.mpr ?_⟩,hhigh,Multiset.disjoint_left.mpr ?_⟩
  · intro x hs hl
    obtain ⟨u,hu,hc⟩ := midS_core p x hs
    rcases midLow_core p x hl with hl|hl <;> have he := core_unique hc hl <;> omega
  · intro x hx hh
    obtain ⟨hhc,hhge⟩ := midH_core p x hh
    rcases Multiset.mem_add.mp hx with hs|hl
    · obtain ⟨u,hu,hc⟩ := midS_core p x hs
      have he := core_unique hc hhc
      omega
    · rcases Multiset.mem_add.mp hl with h|h
      · rcases bits_mem h with rfl|rfl|rfl|rfl <;> omega
      · have he := core_unique (bit3_core h) hhc
        omega
lemma midOut_pos {n : ℕ} (p : MidInput n) : ∀ x∈midOut p, 0<x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h|h
  · rcases Multiset.mem_add.mp h with hs|hl
    · obtain ⟨u,hu,_,j,rfl⟩ := midS_core p x hs
      positivity
    · rcases midLow_core p x hl with hl|hl <;> obtain ⟨_,j,rfl⟩ := hl <;> positivity
  · have hh := (midH_core p x h).2
    omega
lemma midOut_collision {n : ℕ} (p : MidInput n) : ¬ (P3 (midOut p)).Nodup := by
  intro h
  apply low_collision ((midA p)%16) p.ones (Nat.mod_lt _ (by decide)) p.hz
  rw [←midLow_eq p]
  apply Multiset.nodup_of_le ?_ h
  unfold P3
  apply Multiset.map_le_map
  apply Multiset.powersetCard_mono
  unfold midOut
  exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)

lemma mid_filter_large {n : ℕ} (p : MidInput n) : (midOut p).filter LargeCore = midS p := by
  unfold midOut
  simp only [Multiset.filter_add]
  have hS : (midS p).filter LargeCore = midS p := Multiset.filter_eq_self.mpr (midS_core p)
  have hL : (midLow p).filter LargeCore = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := h
    rcases midLow_core p x hx with hl|hl <;> have he := core_unique hc hl <;> omega
  have hH : (midH p).filter LargeCore = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := h
    have he := core_unique hc (midH_core p x hx).1
    omega
  rw [hS,hL,hH,add_zero,add_zero]

lemma mid_filter_tag {n : ℕ} (p : MidInput n) :
    (midOut p).filter (fun x => Core x 3) = (bits (midT p)).map (3*·) := by
  unfold midOut midLow
  simp only [Multiset.filter_add]
  have hS : (midS p).filter (fun x => Core x 3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    obtain ⟨u,hu,hc⟩ := midS_core p x hx
    have he := core_unique hc h
    omega
  have hL : (bits (midR p)).filter (fun x => Core x 3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    have he := core_unique (bit_core hx) h
    omega
  have hH : (midH p).filter (fun x => Core x 3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx h
    have he := core_unique (midH_core p x hx).1 h
    omega
  have hT : ((bits (midT p)).map (3*·)).filter (fun x => Core x 3) =
      (bits (midT p)).map (3*·) := Multiset.filter_eq_self.mpr (fun _ h => bit3_core h)
  rw [hS,hL,hH,hT,zero_add,zero_add,add_zero]

lemma mid_mass3 {n : ℕ} (p : MidInput n) : mass (midOut p) 3 = 3*midT p := by
  unfold mass
  rw [mid_filter_tag, mul_sum_map, bits_sum _ (by have h := midT_bound p; omega)]

lemma midOut_missing {n : ℕ} (p : MidInput n) :
    ∃ x∈fixed, x∉midOut p := by
  obtain ⟨x,hx,hnot⟩ := low_missing ((midA p)%16) p.ones (Nat.mod_lt _ (by decide)) p.hz
  refine ⟨x,hx,?_⟩
  intro hm
  have hfix : Core x 1 ∨ Core x 3 := by
    simp [fixed] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl ⟨by decide,0,by decide⟩
    · exact Or.inl ⟨by decide,1,by decide⟩
    · exact Or.inr ⟨by decide,0,by decide⟩
    · exact Or.inl ⟨by decide,2,by decide⟩
    · exact Or.inr ⟨by decide,1,by decide⟩
  have hle : x≤6 := by simp [fixed] at hx; omega
  rcases Multiset.mem_add.mp hm with h|h
  · rcases Multiset.mem_add.mp h with hs|hl
    · obtain ⟨u,hu,hc⟩ := midS_core p x hs
      rcases hfix with hfix|hfix <;> have he := core_unique hc hfix <;> omega
    · exact hnot (midLow_eq p ▸ hl)
  · have hh := (midH_core p x h).2
    omega

theorem midOut_injective {n : ℕ} (p q : MidInput n) (he : midOut p = midOut q) : p=q := by
  have hS : midS p=midS q := by rw [←mid_filter_large p, ←mid_filter_large q,he]
  have hA : midA p=midA q := by unfold midA; rw [hS]
  have hT : midT p=midT q := by
    have hmass := congrArg (fun x : Multiset ℕ => mass x 3) he
    rw [mid_mass3 p, mid_mass3 q] at hmass
    omega
  have hz : p.ones=q.ones := by
    unfold midT at hT
    rw [hA] at hT
    exact ticket_inj ((midA q)%16) p.ones q.ones (Nat.mod_lt _ (by decide)) p.hz q.hz hT
  have hm : ∀ u, mass (midShrunk p) u = mass (midShrunk q) u := by
    intro u
    rw [← (compressed_spec (midShrunk p)).2.2.1 u,
      ← (compressed_spec (midShrunk q)).2.2.1 u]
    change mass (midS p) u = mass (midS q) u
    rw [hS]
  have hsh : midShrunk p = midShrunk q :=
    mass_recover _ _ (fun x hx => (midShrunk_pos p x hx).1)
      (fun x hx => (midShrunk_pos q x hx).1) hm
  have hrestp : (midShrunk p).map (·+2) = p.rest := by
    unfold midShrunk
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' p.rest]
    apply Multiset.map_congr rfl
    intro x hx
    have hd := (p.hrest x hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hrestq : (midShrunk q).map (·+2) = q.rest := by
    unfold midShrunk
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' q.rest]
    apply Multiset.map_congr rfl
    intro x hx
    have hd := (q.hrest x hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hr : p.rest=q.rest := by rw [←hrestp,←hrestq,hsh]
  have h1 := p.hcard
  have h2 := q.hcard
  have h3 := p.hsum
  have h4 := q.hsum
  rw [hr,hz] at h1 h3
  have ha : p.threes=q.threes := by omega
  have hb : p.fives=q.fives := by omega
  cases p
  cases q
  simp_all

def midInputOf {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=27) (hz : p.parts.count 1≤2) :
    MidInput n where
  ones := p.parts.count 1
  threes := p.parts.count 3
  fives := p.parts.count 5
  rest := p.parts.filter (fun x => 7≤x)
  hz := hz
  hrest := fun x hx => ⟨ho x (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩
  hcard := by
    have he := congrArg Multiset.card (odd_decompose p.parts ho)
    simp only [Multiset.card_add,Multiset.card_replicate] at he
    omega
  hsum := by
    have he := congrArg Multiset.sum (odd_decompose p.parts ho)
    simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at he
    rw [p.parts_sum] at he
    omega

theorem midInputOf_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x ∈ p.parts, Odd x) (hq : ∀ x ∈ q.parts, Odd x)
    (hpk : p.parts.card=27) (hqk : q.parts.card=27)
    (hpz : p.parts.count 1≤2) (hqz : q.parts.count 1≤2)
    (he : midInputOf p hp hpk hpz = midInputOf q hq hqk hqz) : p=q := by
  apply Nat.Partition.ext
  rw [←odd_decompose p.parts hp,←odd_decompose q.parts hq]
  have h1 := congrArg MidInput.ones he
  have h3 := congrArg MidInput.threes he
  have h5 := congrArg MidInput.fives he
  have hr := congrArg MidInput.rest he
  simp only [midInputOf] at h1 h3 h5 hr
  rw [h1,h3,h5,hr]

def midPartition {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=27) (hz : p.parts.count 1≤2) :
    Nat.Partition n where
  parts := midOut (midInputOf p ho hk hz)
  parts_pos := fun hx => midOut_pos _ _ hx
  parts_sum := midOut_sum _

theorem midPartition_properties {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x ∈ p.parts, Odd x) (hk : p.parts.card=27) (hz : p.parts.count 1≤2) :
    (midPartition p ho hk hz).parts.Nodup ∧ (∃ x∈fixed,x∉(midPartition p ho hk hz).parts) ∧
    ¬(P3 (midPartition p ho hk hz).parts).Nodup :=
  ⟨midOut_nodup _,midOut_missing _,midOut_collision _⟩

theorem midPartition_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x ∈ p.parts, Odd x) (hq : ∀ x ∈ q.parts, Odd x)
    (hpk : p.parts.card=27) (hqk : q.parts.card=27)
    (hpz : p.parts.count 1≤2) (hqz : q.parts.count 1≤2)
    (he : midPartition p hp hpk hpz = midPartition q hq hqk hqz) : p=q := by
  have hh := congrArg Nat.Partition.parts he
  exact midInputOf_inj p q hp hq hpk hqk hpz hqz (midOut_injective _ _ hh)


end
end TriplePartition
#print axioms TriplePartition.midPartition_properties
#print axioms TriplePartition.midPartition_inj


namespace TriplePartition
open Multiset Finset
noncomputable section

def tinyExceptional : Finset ℕ := {1,2,3,6}
theorem cutoff_tiny {k : ℕ} (hk : k∈tinyExceptional) :
    0<k ∧ k*k+12*k+32≤140 := by
  simp [tinyExceptional] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> norm_num
theorem feasible_tiny {k n : ℕ} (a : Fin k → ℕ) (hweight : n = 2*(∑ i, a i)+k)
    (hn : 140 ≤ n) (hk : k ∈ tinyExceptional) :
    16 + ∑ i, baseVal a i ≤ n := by
  have h := baseVal_sum a
  have hc := (cutoff_tiny hk).2
  omega

def tinyPartition {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 140 ≤ n) : Nat.Partition n where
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
        (feasible_tiny _ (halfFun_weight p rfl ho) hn hk)

theorem tinyPartition_inj {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts, Odd x) (hq : ∀ x∈q.parts, Odd x)
    (hpk : p.parts.card∈tinyExceptional) (hqk : q.parts.card∈tinyExceptional)
    (hn : 140≤n)
    (he : tinyPartition p hp hpk hn = tinyPartition q hq hqk hn) : p=q := by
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

theorem tinyPartition_contains_fixed {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 140 ≤ n) : fixed.val ≤ (tinyPartition p ho hk hn).parts :=
  Finset.val_le_iff.mpr (tailSet_contains_fixed _)

theorem tinyPartition_nodup {n : ℕ} (p : Nat.Partition n)
    (ho : ∀ x∈p.parts, Odd x) (hk : p.parts.card ∈ tinyExceptional)
    (hn : 140 ≤ n) : (tinyPartition p ho hk hn).parts.Nodup :=
  (tailSet n (halfFun p rfl)).nodup



lemma exceptional_tiny_mid_big {k : ℕ} (h : k∈exceptional) :
    k∈tinyExceptional ∨ k=27 ∨ k=486 := by
  simp [exceptional,tinyExceptional] at *
  tauto

theorem tiny_mid_ne {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts,Odd x) (hq : ∀ x∈q.parts,Odd x)
    (hpk : p.parts.card ∈ tinyExceptional) (hqk : q.parts.card=27)
    (hqz : q.parts.count 1≤2) (hn : 140≤n) :
    tinyPartition p hp hpk hn ≠ midPartition q hq hqk hqz := by
  intro he
  obtain ⟨x,hx,hnot⟩ := (midPartition_properties q hq hqk hqz).2.1
  have hmem : x∈(tinyPartition p hp hpk hn).parts :=
    Multiset.mem_of_le (tinyPartition_contains_fixed _ _ _ _) hx
  rw [he] at hmem
  exact hnot hmem

theorem tiny_big_ne {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts,Odd x) (hq : ∀ x∈q.parts,Odd x)
    (hpk : p.parts.card ∈ tinyExceptional) (hqk : q.parts.card=486)
    (hqz : q.parts.count 1≤2) (hn : 140≤n) :
    tinyPartition p hp hpk hn ≠ bigPartition q hq hqk hqz := by
  intro he
  have hmem : 3∈(tinyPartition p hp hpk hn).parts :=
    Multiset.mem_of_le (tinyPartition_contains_fixed _ _ _ _) (by decide)
  rw [he] at hmem
  exact (bigPartition_properties q hq hqk hqz).2.1 hmem

theorem mid_big_ne {n : ℕ} (p q : Nat.Partition n)
    (hp : ∀ x∈p.parts,Odd x) (hq : ∀ x∈q.parts,Odd x)
    (hpk : p.parts.card=27) (hqk : q.parts.card=486)
    (hpz : p.parts.count 1≤2) (hqz : q.parts.count 1≤2) :
    midPartition p hp hpk hpz ≠ bigPartition q hq hqk hqz := by
  intro he
  let m := midInputOf p hp hpk hpz
  let b := bigInputOf q hq hqk hqz
  have hmass := congrArg (fun x : Nat.Partition n => mass x.parts 3) he
  change mass (midOut m) 3 = mass (bigOut b) 3 at hmass
  have hbig : mass (bigOut b) 3 = 186*2^b.ones := by
    unfold mass
    rw [filter_tag,tag_sum _ b.hz]
  rw [mid_mass3,hbig] at hmass
  have hb := midT_bound m
  have hp : 0<(2:ℕ)^b.ones := by positivity
  omega

def tailMap140 {n : ℕ} (hn : 140≤n) (p : ↥(lossSet n)) : ↥(badSet n) := by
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
      refine ⟨tinyPartition p.val hp.1 hs hn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      refine ⟨tinyPartition_nodup _ _ _ _,collision_of_fixed _ ?_⟩
      have hf := tinyPartition_contains_fixed p.val hp.1 hs hn
      exact (show ({1,2,3,4,6}:Multiset ℕ) ≤ fixed.val from by decide).trans hf

theorem tailMap140_inj {n : ℕ} (hn : 140≤n) : Function.Injective (tailMap140 hn) := by
  intro p q h
  have hp := (Finset.mem_filter.mp p.property).2
  have hq := (Finset.mem_filter.mp q.property).2
  have hh := congrArg Subtype.val h
  apply Subtype.ext
  by_cases pk27 : p.val.parts.card=27
  · by_cases qk27 : q.val.parts.card=27
    · simp only [tailMap140,pk27,qk27,dif_pos] at hh
      exact midPartition_inj _ _ hp.1 hq.1 pk27 qk27 hp.2.2 hq.2.2 hh
    · by_cases qk486 : q.val.parts.card=486
      · simp only [tailMap140,pk27,qk27,qk486,dif_pos,dif_neg] at hh
        exact False.elim (mid_big_ne _ _ hp.1 hq.1 pk27 qk486 hp.2.2 hq.2.2 hh)
      · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
        simp only [tailMap140,pk27,qk27,qk486,dif_pos,dif_neg] at hh
        exact False.elim (tiny_mid_ne _ _ hq.1 hp.1 qs pk27 hp.2.2 hn hh.symm)
  · by_cases pk486 : p.val.parts.card=486
    · by_cases qk27 : q.val.parts.card=27
      · simp only [tailMap140,pk27,pk486,qk27,dif_pos,dif_neg] at hh
        exact False.elim (mid_big_ne _ _ hq.1 hp.1 qk27 pk486 hq.2.2 hp.2.2 hh.symm)
      · by_cases qk486 : q.val.parts.card=486
        · simp only [tailMap140,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact bigPartition_inj _ _ hp.1 hq.1 pk486 qk486 hp.2.2 hq.2.2 hh
        · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
          simp only [tailMap140,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact False.elim (tiny_big_ne _ _ hq.1 hp.1 qs pk486 hp.2.2 hn hh.symm)
    · have ps := (exceptional_tiny_mid_big hp.2.1).resolve_right (fun h => h.elim pk27 pk486)
      by_cases qk27 : q.val.parts.card=27
      · simp only [tailMap140,pk27,pk486,qk27,dif_pos,dif_neg] at hh
        exact False.elim (tiny_mid_ne _ _ hp.1 hq.1 ps qk27 hq.2.2 hn hh)
      · by_cases qk486 : q.val.parts.card=486
        · simp only [tailMap140,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact False.elim (tiny_big_ne _ _ hp.1 hq.1 ps qk486 hq.2.2 hn hh)
        · have qs := (exceptional_tiny_mid_big hq.2.1).resolve_right (fun h => h.elim qk27 qk486)
          simp only [tailMap140,pk27,pk486,qk27,qk486,dif_pos,dif_neg] at hh
          exact tinyPartition_inj _ _ hp.1 hq.1 ps qs hn hh

theorem tail_loss_le_bad140 (n : ℕ) (hn : 140≤n) :
    (lossSet n).card ≤ (badSet n).card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (tailMap140 hn) (tailMap140_inj hn)

theorem infinite_tail_solution140 (n : ℕ) (hn : 140≤n) :
    (nodupImages n).card ≤ (oddImages n).card := by
  have hpos : 0<n := by omega
  have h1 := nodupImages_le_good n hpos
  have h2 := good_card n
  have h3 := goodOdd_le_oddImages n hpos
  have h4 := goodOdd_card n
  have h5 := euler_cardinality n
  have h6 := tail_loss_le_bad140 n hn
  omega
end
end TriplePartition

namespace Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three_tail140 (n : ℕ) (hn : 140 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  rw [exact_oddCount,exact_distinctCount]
  exact TriplePartition.infinite_tail_solution140 n hn
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three_tail140


namespace TripleFinite
def Good (P : ℕ → Prop) (step lo : ℕ) : List ℕ → Prop
| [] => True
| a::l => lo ≤ a ∧ P a ∧ Good P step (a+step) l

def tuples (P : ℕ → Prop) [DecidablePred P] (step : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
| 0,n,_ => if n=0 then [[]] else []
| k+1,n,lo => ((List.range (n+1)).filter fun a => decide (lo≤a ∧ P a ∧ a*(k+1)≤n)).flatMap fun a => (tuples P step k (n-a) (a+step)).map (List.cons a)

lemma good_ge {P : ℕ→Prop} {δ lo : ℕ} {l : List ℕ} (h : Good P δ lo l) : ∀ x∈l, lo≤x := by
  induction l generalizing lo with
  | nil => simp
  | cons a t ih =>
    change lo≤a ∧ P a ∧ Good P δ (a+δ) t at h
    rcases h with ⟨ha,hP,ht⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · simpa [hx] using ha
    · have := ih ht x hx; omega

lemma mulLen_le_sum (lo : ℕ) (l : List ℕ) (h : ∀x∈l,lo≤x) : lo*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have H := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have H' := h a (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

lemma mem_tuples (P : ℕ→Prop) [DecidablePred P] (δ k n lo : ℕ) (l : List ℕ) :
  l∈tuples P δ k n lo ↔ l.length=k ∧ l.sum=n ∧ Good P δ lo l := by
  induction k generalizing n lo l with
  | zero => cases l <;> simp [tuples,Good,eq_comm]
  | succ k ih =>
    cases l with
    | nil => simp [tuples]
    | cons a t =>
      constructor
      · intro H
        rw [tuples] at H
        rcases List.mem_flatMap.mp H with ⟨b,Hb,Ht⟩
        have Hb' : b<n+1 ∧ lo≤b ∧ P b ∧ b*(k+1)≤n := by simpa using Hb
        rcases List.mem_map.mp Ht with ⟨v,Hv,Hav⟩
        injection Hav with hb hv
        subst b; subst v
        have Hrec := (ih (n-a) (a+δ) t).mp Hv
        have ha : a≤n := by nlinarith [Hb'.2.2.2]
        simp only [List.length_cons,List.sum_cons,Good]
        exact ⟨by omega,by omega,Hb'.2.1,Hb'.2.2.1,Hrec.2.2⟩
      · intro H
        rcases H with ⟨hlen,hsum,hgood⟩
        change lo≤a ∧ P a ∧ Good P δ (a+δ) t at hgood
        simp only [List.length_cons,List.sum_cons] at hlen hsum
        have hbound := mulLen_le_sum a t (fun x hx => by have := good_ge hgood.2.2 x hx; omega)
        have hmul : a*(k+1)≤n := by
          rw [show k=t.length by omega,Nat.mul_succ]
          omega
        rw [tuples]
        apply List.mem_flatMap.mpr
        refine ⟨a,?_,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
        · simp [hgood.1,hgood.2.1,hmul,show a<n+1 by omega]
        · exact (ih (n-a) (a+δ) t).mpr ⟨by omega,by omega,hgood.2.2⟩

lemma good_of_pairwise (P : ℕ→Prop) (δ lo : ℕ) (l : List ℕ)
    (hs : l.Pairwise (fun a b=>a+δ≤b)) (hP : ∀x∈l,P x) (hlo : ∀x∈l,lo≤x) :
    Good P δ lo l := by
  induction l generalizing lo with
  | nil => trivial
  | cons a t ih =>
    rcases List.pairwise_cons.mp hs with ⟨ha,ht⟩
    exact ⟨hlo a (by simp),hP a (by simp), ih (a+δ) ht (fun x hx=>hP x (List.mem_cons_of_mem _ hx)) ha⟩

lemma strict_of_sort_nodup {l : List ℕ} (h : l.Pairwise (·≤·)) (hn : l.Nodup) :
    l.Pairwise (fun a b => a+1≤b) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.pairwise_cons.mp h with ⟨ha,ht⟩
    rcases List.nodup_cons.mp hn with ⟨hna,hnt⟩
    apply List.pairwise_cons.mpr
    refine ⟨fun x hx => ?_,ih ht hnt⟩
    have H := ha x hx
    have Hne : a ≠ x := by intro h'; subst x; exact hna hx
    omega

theorem odd_sorted_mem (n : ℕ) (p : Nat.Partition n) (hp : ∀ x∈p.parts,Odd x) :
    p.parts.sort ∈ tuples Odd 0 p.parts.card n 1 := by
  apply (mem_tuples Odd 0 p.parts.card n 1 _).mpr
  refine ⟨by simp, ?_,good_of_pairwise _ _ _ _ ?_ ?_ ?_⟩
  · have h := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
    simpa only [Multiset.sum_coe,p.parts_sum] using h
  · simpa using Multiset.pairwise_sort p.parts (·≤·)
  · intro x hx; exact hp x (Multiset.mem_sort _ |>.mp hx)
  · intro x hx; exact p.parts_pos (Multiset.mem_sort _ |>.mp hx)

theorem strict_sorted_mem (n : ℕ) (p : Nat.Partition n) (hp : p.parts.Nodup) :
    p.parts.sort ∈ tuples (fun _ => True) 1 p.parts.card n 1 := by
  apply (mem_tuples (fun _ => True) 1 p.parts.card n 1 _).mpr
  refine ⟨by simp, ?_,good_of_pairwise _ _ _ _ ?_ (by simp) ?_⟩
  · have h := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
    simpa only [Multiset.sum_coe,p.parts_sum] using h
  · exact strict_of_sort_nodup (Multiset.pairwise_sort p.parts (·≤·)) (Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hp))
  · intro x hx; exact p.parts_pos (Multiset.mem_sort _ |>.mp hx)

def coeff (j : ℕ) : List ℕ → ℕ × ℕ × ℕ
| [] => (0,0,0)
| a::l => let (s1,s2,s3) := coeff j l; (s1+a^j,s2+a^j*s1,s3+a^j*s2)

lemma sum_mul_map (M : Multiset ℕ) (a : ℕ) : (M.map (a*·)).sum = a*M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih => simp [ih,Nat.mul_add]

lemma esymm_cons' (a : ℕ) (M : Multiset ℕ) (k : ℕ) :
    (a::ₘ M).esymm (k+1) = M.esymm (k+1) + a*M.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  have he : ((M.powersetCard k).map fun t => (a::ₘt).prod) =
      (((M.powersetCard k).map Multiset.prod).map (a*·)) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro t ht
    simp
  rw [show ((M.powersetCard k).map (Multiset.prod ∘ Multiset.cons a)) =
      ((M.powersetCard k).map fun t => (a::ₘt).prod) from rfl,he,sum_mul_map]

lemma coeff_eq (j : ℕ) (l : List ℕ) :
    (coeff j l).1 = ((l:Multiset ℕ).map (·^j)).esymm 1 ∧
    (coeff j l).2.1 = ((l:Multiset ℕ).map (·^j)).esymm 2 ∧
    (coeff j l).2.2 = ((l:Multiset ℕ).map (·^j)).esymm 3 := by
  induction l with
  | nil => simp [coeff,Multiset.esymm,Multiset.powersetCard_zero_right]
  | cons a l ih =>
    change (coeff j (a::l)).1 = ((a::ₘ(l:Multiset ℕ)).map (·^j)).esymm 1 ∧
      (coeff j (a::l)).2.1 = ((a::ₘ(l:Multiset ℕ)).map (·^j)).esymm 2 ∧
      (coeff j (a::l)).2.2 = ((a::ₘ(l:Multiset ℕ)).map (·^j)).esymm 3
    rcases hc : coeff j l with ⟨s1,s2,s3⟩
    rw [Multiset.map_cons,esymm_cons',esymm_cons',esymm_cons']
    simp only [coeff,hc,Multiset.esymm_zero,mul_one]
    rw [hc] at ih
    simp only [Prod.fst,Prod.snd] at ih
    rw [←ih.1,←ih.2.1,←ih.2.2]
    simp

def tripleProd (M : Multiset ℕ) := (M.powersetCard 3).map Multiset.prod

lemma esymm_pow_eq (M : Multiset ℕ) (j : ℕ) :
    (M.map (·^j)).esymm 3 = ((tripleProd M).map (·^j)).sum := by
  unfold Multiset.esymm tripleProd
  rw [Multiset.powersetCard_map,Multiset.map_map,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro T hT
  simp [Function.comp_apply,Multiset.prod_map_pow]

def signature (l : List ℕ) : ℕ :=
  (l.length.choose 3) * 10^30 + (coeff 1 l).2.2 * 10^13 + (coeff 2 l).2.2

def imageCode (M : Multiset ℕ) : ℕ :=
  M.card * 10^30 + M.sum * 10^13 + (M.map (·^2)).sum

lemma signature_eq (l : List ℕ) :
    signature l = imageCode (tripleProd (l:Multiset ℕ)) := by
  unfold signature imageCode
  rw [(coeff_eq 1 l).2.2,(coeff_eq 2 l).2.2,esymm_pow_eq,esymm_pow_eq]
  simp [tripleProd,Multiset.card_powersetCard]

def dedupAdj : List ℕ→List ℕ
| [] => []
| [a] => [a]
| a::b::t => if a=b then dedupAdj (b::t) else a::dedupAdj (b::t)

lemma mem_dedupAdj (x : ℕ) (l : List ℕ) : x∈dedupAdj l ↔ x∈l := by
  induction l with
  | nil => simp [dedupAdj]
  | cons a t ih =>
    cases t with
    | nil => simp [dedupAdj]
    | cons b t =>
      by_cases h:a=b
      · subst b; simp [dedupAdj,ih]
      · simp [dedupAdj,h,ih]

def strictAdj : List ℕ→Bool
| [] => true
| [_] => true
| a::b::t => decide (a<b) && strictAdj (b::t)

lemma strictAdj_nodup (l : List ℕ) (h : strictAdj l=true) : l.Nodup := by
  have hh : l.IsChain (·<·) := by
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t =>
        simp only [strictAdj,Bool.and_eq_true,decide_eq_true_eq] at h
        exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩
  exact (List.isChain_iff_pairwise.mp hh).imp fun h => ne_of_lt h

end TripleFinite
#print axioms TripleFinite.mem_tuples
#print axioms TripleFinite.odd_sorted_mem
#print axioms TripleFinite.strict_sorted_mem

#print axioms TripleFinite.signature_eq
#print axioms TripleFinite.mem_dedupAdj
#print axioms TripleFinite.strictAdj_nodup


namespace TripleFinite
open Finset Multiset
def codes (raw : List ℕ) : List ℕ := dedupAdj (raw.mergeSort (·≤·))

lemma mem_codes (x : ℕ) (raw : List ℕ) : x∈codes raw ↔ x∈raw := by
  unfold codes
  rw [mem_dedupAdj]
  exact (List.mergeSort_perm _ _).mem_iff

lemma good_prop {P : ℕ→Prop} {δ lo : ℕ} {l : List ℕ} (h : Good P δ lo l) :
    ∀ x∈l, P x := by
  induction l generalizing lo with
  | nil => simp
  | cons a t ih =>
    change lo≤a ∧ P a ∧ Good P δ (a+δ) t at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.2.1
    · exact ih h.2.2 x hx

def allOdd (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k => tuples Odd 0 k n 1
def oddCodes (n : ℕ) : List ℕ := codes ((allOdd n).map signature)

theorem oddCodes_lower (n : ℕ) (hs : strictAdj (oddCodes n)=true) :
    (oddCodes n).length ≤ (TriplePartition.oddImages n).card := by
  classical
  rw [← List.toFinset_card_of_nodup (strictAdj_nodup _ hs)]
  refine (Finset.card_le_card (t := (TriplePartition.oddImages n).image imageCode) ?_).trans Finset.card_image_le
  intro x hx
  have h := (mem_codes x ((allOdd n).map signature)).mp (List.mem_toFinset.mp hx)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,hk,ht⟩ := List.mem_flatMap.mp hl
  obtain ⟨hLen,hSum,hGood⟩ := (mem_tuples Odd 0 k n 1 l).mp ht
  let p : Nat.Partition n := ⟨(l : Multiset ℕ),fun hx => good_ge hGood _ hx,by simpa using hSum⟩
  have hpodd : ∀ y∈p.parts,Odd y := fun y hy => good_prop hGood y hy
  refine Finset.mem_image.mpr ⟨TriplePartition.P3 p.parts, ?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,TriplePartition.P3_odd _ hpodd⟩
  · exact (signature_eq l).symm

def products : List ℕ → ℕ → List ℕ
| [],0 => [1]
| [],_+1 => []
| _::_,0 => [1]
| a::l,k+1 => products l (k+1) ++ (products l k).map (a*·)

lemma products_eq (l : List ℕ) (k : ℕ) :
    (products l k : Multiset ℕ) = ((l:Multiset ℕ).powersetCard k).map Multiset.prod := by
  induction l generalizing k with
  | nil => cases k <;> simp [products,Multiset.powersetCard_zero_left,Multiset.powersetCard_zero_right]
  | cons a l ih =>
    cases k with
    | zero => simp [products,Multiset.powersetCard_zero_left]
    | succ k =>
      change (products (a::l) (k+1) : Multiset ℕ) =
        ((a::ₘ(l:Multiset ℕ)).powersetCard (k+1)).map Multiset.prod
      rw [Multiset.powersetCard_cons,Multiset.map_add,Multiset.map_map]
      change (↑(products l (k+1)) : Multiset ℕ) + ((products l k : List ℕ) : Multiset ℕ).map (a*·) = _
      rw [ih (k+1),ih k,Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro t ht
      simp

def longStrict (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    if 4≤k then (tuples (fun _ => True) 1 k n 1).filter fun l => decide (products l 3).Nodup else []
def singletonProducts (n : ℕ) : List ℕ :=
  codes ((tuples (fun _ => True) 0 3 n 1).map List.prod)

lemma sorted_length_le (n : ℕ) (p : Nat.Partition n) : p.parts.card≤n := by
  have h := mulLen_le_sum 1 p.parts.sort (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx))
  rw [Multiset.length_sort,one_mul] at h
  have hs := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
  simp only [Multiset.sum_coe,p.parts_sum] at hs
  rwa [hs] at h

lemma plain_sorted_mem (n : ℕ) (p : Nat.Partition n) :
    p.parts.sort∈tuples (fun _ => True) 0 p.parts.card n 1 := by
  apply (mem_tuples _ _ _ _ _ _).mpr
  refine ⟨by simp, ?_,good_of_pairwise _ _ _ _ ?_ (by simp) ?_⟩
  · have hs := congrArg Multiset.sum (Multiset.sort_eq p.parts (·≤·))
    simpa only [Multiset.sum_coe,p.parts_sum] using hs
  · simpa using Multiset.pairwise_sort p.parts (·≤·)
  · intro x hx; exact p.parts_pos ((Multiset.mem_sort _).mp hx)

def candidateD (n : ℕ) : Finset (Multiset ℕ) :=
  {0} ∪ (singletonProducts n).toFinset.image (fun x => ({x}:Multiset ℕ)) ∪
    (longStrict n).toFinset.image (fun l : List ℕ => tripleProd (l : Multiset ℕ))

theorem nodupImages_subset_candidates (n : ℕ) :
    TriplePartition.nodupImages n ⊆ candidateD n := by
  classical
  intro m hm
  obtain ⟨hh,hn⟩ := Finset.mem_filter.mp hm
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hh
  by_cases hshort : p.parts.card<3
  · have hz := TriplePartition.P3_zero_of_short _ hshort
    rw [hz]
    unfold candidateD
    simp
  · by_cases h3 : p.parts.card=3
    · have hsingle : TriplePartition.P3 p.parts = {p.parts.prod} := by
        unfold TriplePartition.P3
        rw [←h3,Multiset.powersetCard_self]
        simp
      rw [hsingle]
      unfold candidateD
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨p.parts.prod,List.mem_toFinset.mpr ?_,rfl⟩
      apply (mem_codes _ _).mpr
      apply List.mem_map.mpr
      refine ⟨p.parts.sort,?_,?_⟩
      · simpa [h3] using plain_sorted_mem n p
      · have hh := congrArg Multiset.prod (Multiset.sort_eq p.parts (·≤·))
        exact (Multiset.prod_coe (p.parts.sort)).symm.trans hh
    · have hlong : 3<p.parts.card := by omega
      have hp := TriplePartition.nodup_input_of_long_nodup_output _ hlong hn
      unfold candidateD
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨p.parts.sort,List.mem_toFinset.mpr ?_,?_⟩
      · unfold longStrict
        apply List.mem_flatMap.mpr
        refine ⟨p.parts.card,List.mem_range.mpr (by have h:=sorted_length_le n p; omega),?_⟩
        rw [if_pos (by omega)]
        apply List.mem_filter.mpr
        refine ⟨strict_sorted_mem n p hp,?_⟩
        apply decide_eq_true
        apply Multiset.coe_nodup.mp
        rw [products_eq,Multiset.sort_eq]
        exact hn
      · unfold tripleProd TriplePartition.P3
        rw [Multiset.sort_eq]

theorem nodupImages_upper (n : ℕ) :
    (TriplePartition.nodupImages n).card ≤
      1+(longStrict n).length+(singletonProducts n).length := by
  have h1 := Finset.card_le_card (nodupImages_subset_candidates n)
  unfold candidateD at h1
  have h2 := Finset.card_union_le (({0}:Finset (Multiset ℕ)) ∪ (singletonProducts n).toFinset.image (fun x => ({x}:Multiset ℕ)))
    ((longStrict n).toFinset.image (fun l : List ℕ => tripleProd (l:Multiset ℕ)))
  have h3 := Finset.card_union_le ({0}:Finset (Multiset ℕ))
    ((singletonProducts n).toFinset.image (fun x => ({x}:Multiset ℕ)))
  have h4 := (Finset.card_image_le (s := (singletonProducts n).toFinset) (f := fun x => ({x}:Multiset ℕ))).trans (List.toFinset_card_le _)
  have h5 := (Finset.card_image_le (s := (longStrict n).toFinset) (f := fun l : List ℕ => tripleProd (l:Multiset ℕ))).trans (List.toFinset_card_le _)
  simp only [Finset.card_singleton] at h3
  omega

def smallCheck (n : ℕ) : Bool :=
  strictAdj (oddCodes n) && decide (1+(longStrict n).length+(singletonProducts n).length ≤(oddCodes n).length)

theorem smallCheck_sound (n : ℕ) (h : smallCheck n=true) :
    Arxiv.«2408.13346».distinctCount 3 n ≤ Arxiv.«2408.13346».oddCount 3 n := by
  simp only [smallCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [Arxiv.«2408.13346».exact_distinctCount,Arxiv.«2408.13346».exact_oddCount]
  exact (nodupImages_upper n).trans (h.2.trans (oddCodes_lower n h.1))

end TripleFinite
#print axioms TripleFinite.smallCheck_sound
