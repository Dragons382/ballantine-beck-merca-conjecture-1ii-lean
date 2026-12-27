module

public import UpperFast

/-! # UpperSmart: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open Finset
namespace TripleFinite
lemma countFast_one (n lo : ℕ) : countFast 1 n lo=if lo≤n ∧ Odd n then 1 else 0 := by
  simp only [countFast,Nat.zero_add,Nat.div_one]
  let L := (List.range (n+1)).filter fun a => decide (lo≤a ∧ Odd a)
  have hnd : L.Nodup := List.Nodup.filter _ List.nodup_range
  change (L.map (fun a => if n-a=0 then 1 else 0)).sum = _
  rw [←List.sum_toFinset _ hnd]
  have hmem (a : ℕ) : a∈L.toFinset ↔ a≤n ∧ lo≤a ∧ Odd a := by
    simp [L,List.mem_filter,List.mem_range,Nat.lt_succ_iff]
  by_cases h : lo≤n ∧ Odd n
  · rw [if_pos h,Finset.sum_eq_single n]
    · simp
    · intro b hb hne
      have hle := (hmem b).mp hb
      simp [show n-b≠0 by omega]
    · intro hnot
      exact False.elim (hnot ((hmem n).mpr ⟨le_rfl,h⟩))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have he := (hmem b).mp hb
    have hne : b≠n := by intro hbn; subst b; exact h he.2
    simp [show n-b≠0 by omega]
def countSmart : ℕ → ℕ → ℕ → ℕ
| 0,n,_ => if n=0 then 1 else 0
| 1,n,lo => if lo≤n ∧ Odd n then 1 else 0
| k+2,n,lo => (((List.range (n/(k+2)+1)).filter fun a => decide (lo≤a ∧ Odd a)).map fun a => countSmart (k+1) (n-a) a).sum
theorem countSmart_eq (k n lo : ℕ) : countSmart k n lo=countFast k n lo := by
  induction k generalizing n lo with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact (countFast_one _ _).symm
    | succ k => simp only [countSmart,countFast,ih]
end TripleFinite
#print axioms TripleFinite.countSmart_eq
