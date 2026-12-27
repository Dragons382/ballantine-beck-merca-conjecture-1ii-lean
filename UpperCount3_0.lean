module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6

/-! # UpperCount3_0: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_27_9 : countSmart 3 27 9=1 := by
  rw [countSmart]
  have hf : (List.range (27/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_18_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_29_7 : countSmart 3 29 7=4 := by
  rw [countSmart]
  have hf : (List.range (29/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_22_7,c_2_20_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_29_9 : countSmart 3 29 9=1 := by
  rw [countSmart]
  have hf : (List.range (29/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_20_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_31_7 : countSmart 3 31 7=5 := by
  rw [countSmart]
  have hf : (List.range (31/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_24_7,c_2_22_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_31_9 : countSmart 3 31 9=2 := by
  rw [countSmart]
  have hf : (List.range (31/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_22_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_33_7 : countSmart 3 33 7=7 := by
  rw [countSmart]
  have hf : (List.range (33/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_26_7,c_2_24_9,c_2_22_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_33_9 : countSmart 3 33 9=3 := by
  rw [countSmart]
  have hf : (List.range (33/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_24_9,c_2_22_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_33_11 : countSmart 3 33 11=1 := by
  rw [countSmart]
  have hf : (List.range (33/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_22_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_35_5 : countSmart 3 35 5=14 := by
  rw [countSmart]
  have hf : (List.range (35/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_5,c_2_28_7,c_2_26_9,c_2_24_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_35_7 : countSmart 3 35 7=8 := by
  rw [countSmart]
  have hf : (List.range (35/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_28_7,c_2_26_9,c_2_24_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_35_9 : countSmart 3 35 9=4 := by
  rw [countSmart]
  have hf : (List.range (35/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_26_9,c_2_24_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_35_11 : countSmart 3 35 11=1 := by
  rw [countSmart]
  have hf : (List.range (35/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_24_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_37_5 : countSmart 3 37 5=16 := by
  rw [countSmart]
  have hf : (List.range (37/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_5,c_2_30_7,c_2_28_9,c_2_26_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_37_7 : countSmart 3 37 7=10 := by
  rw [countSmart]
  have hf : (List.range (37/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_7,c_2_28_9,c_2_26_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_37_9 : countSmart 3 37 9=5 := by
  rw [countSmart]
  have hf : (List.range (37/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_28_9,c_2_26_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_37_11 : countSmart 3 37 11=2 := by
  rw [countSmart]
  have hf : (List.range (37/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_26_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_39_5 : countSmart 3 39 5=19 := by
  rw [countSmart]
  have hf : (List.range (39/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_5,c_2_32_7,c_2_30_9,c_2_28_11,c_2_26_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_39_7 : countSmart 3 39 7=12 := by
  rw [countSmart]
  have hf : (List.range (39/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_7,c_2_30_9,c_2_28_11,c_2_26_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_39_9 : countSmart 3 39 9=7 := by
  rw [countSmart]
  have hf : (List.range (39/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_9,c_2_28_11,c_2_26_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_39_11 : countSmart 3 39 11=3 := by
  rw [countSmart]
  have hf : (List.range (39/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_28_11,c_2_26_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_39_13 : countSmart 3 39 13=1 := by
  rw [countSmart]
  have hf : (List.range (39/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_26_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_3 : countSmart 3 41 3=30 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_3,c_2_36_5,c_2_34_7,c_2_32_9,c_2_30_11,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_5 : countSmart 3 41 5=21 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_5,c_2_34_7,c_2_32_9,c_2_30_11,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_7 : countSmart 3 41 7=14 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_7,c_2_32_9,c_2_30_11,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_9 : countSmart 3 41 9=8 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_9,c_2_30_11,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_11 : countSmart 3 41 11=4 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_11,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_41_13 : countSmart 3 41 13=1 := by
  rw [countSmart]
  have hf : (List.range (41/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_28_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_3 : countSmart 3 43 3=33 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_3,c_2_38_5,c_2_36_7,c_2_34_9,c_2_32_11,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_5 : countSmart 3 43 5=24 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_5,c_2_36_7,c_2_34_9,c_2_32_11,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_7 : countSmart 3 43 7=16 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_7,c_2_34_9,c_2_32_11,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_9 : countSmart 3 43 9=10 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_9,c_2_32_11,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_11 : countSmart 3 43 11=5 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_11,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_43_13 : countSmart 3 43 13=2 := by
  rw [countSmart]
  have hf : (List.range (43/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_3 : countSmart 3 45 3=37 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_3,c_2_40_5,c_2_38_7,c_2_36_9,c_2_34_11,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_5 : countSmart 3 45 5=27 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_5,c_2_38_7,c_2_36_9,c_2_34_11,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_7 : countSmart 3 45 7=19 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_7,c_2_36_9,c_2_34_11,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_9 : countSmart 3 45 9=12 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_9,c_2_34_11,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_11 : countSmart 3 45 11=7 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_11,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_13 : countSmart 3 45 13=3 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_13,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_45_15 : countSmart 3 45 15=1 := by
  rw [countSmart]
  have hf : (List.range (45/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_30_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_1 : countSmart 3 47 1=52 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_1,c_2_44_3,c_2_42_5,c_2_40_7,c_2_38_9,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_3 : countSmart 3 47 3=40 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_3,c_2_42_5,c_2_40_7,c_2_38_9,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_5 : countSmart 3 47 5=30 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_5,c_2_40_7,c_2_38_9,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_7 : countSmart 3 47 7=21 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_7,c_2_38_9,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_9 : countSmart 3 47 9=14 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_9,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_11 : countSmart 3 47 11=8 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_11,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_13 : countSmart 3 47 13=4 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_13,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_47_15 : countSmart 3 47 15=1 := by
  rw [countSmart]
  have hf : (List.range (47/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_32_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_1 : countSmart 3 49 1=56 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_1,c_2_46_3,c_2_44_5,c_2_42_7,c_2_40_9,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_3 : countSmart 3 49 3=44 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_3,c_2_44_5,c_2_42_7,c_2_40_9,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_5 : countSmart 3 49 5=33 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_5,c_2_42_7,c_2_40_9,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_7 : countSmart 3 49 7=24 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_7,c_2_40_9,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_9 : countSmart 3 49 9=16 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_9,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_11 : countSmart 3 49 11=10 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_11,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_13 : countSmart 3 49 13=5 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_13,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_49_15 : countSmart 3 49 15=2 := by
  rw [countSmart]
  have hf : (List.range (49/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_1 : countSmart 3 51 1=61 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_1,c_2_48_3,c_2_46_5,c_2_44_7,c_2_42_9,c_2_40_11,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_5 : countSmart 3 51 5=37 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_5,c_2_44_7,c_2_42_9,c_2_40_11,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_7 : countSmart 3 51 7=27 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_7,c_2_42_9,c_2_40_11,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_9 : countSmart 3 51 9=19 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_9,c_2_40_11,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_11 : countSmart 3 51 11=12 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_11,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_13 : countSmart 3 51 13=7 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_13,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_15 : countSmart 3 51 15=3 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_15,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_51_17 : countSmart 3 51 17=1 := by
  rw [countSmart]
  have hf : (List.range (51/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_34_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_3 : countSmart 3 53 3=52 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_3,c_2_48_5,c_2_46_7,c_2_44_9,c_2_42_11,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_5 : countSmart 3 53 5=40 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_5,c_2_46_7,c_2_44_9,c_2_42_11,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_7 : countSmart 3 53 7=30 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_7,c_2_44_9,c_2_42_11,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_9 : countSmart 3 53 9=21 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_9,c_2_42_11,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_11 : countSmart 3 53 11=14 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_11,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_13 : countSmart 3 53 13=8 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_13,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_15 : countSmart 3 53 15=4 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_15,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_53_17 : countSmart 3 53 17=1 := by
  rw [countSmart]
  have hf : (List.range (53/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_36_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_3 : countSmart 3 55 3=56 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_3,c_2_50_5,c_2_48_7,c_2_46_9,c_2_44_11,c_2_42_13,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_5 : countSmart 3 55 5=44 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_5,c_2_48_7,c_2_46_9,c_2_44_11,c_2_42_13,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_9 : countSmart 3 55 9=24 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_9,c_2_44_11,c_2_42_13,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_11 : countSmart 3 55 11=16 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_11,c_2_42_13,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_13 : countSmart 3 55 13=10 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_13,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_15 : countSmart 3 55 15=5 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_15,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_55_17 : countSmart 3 55 17=2 := by
  rw [countSmart]
  have hf : (List.range (55/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_3 : countSmart 3 57 3=61 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_3,c_2_52_5,c_2_50_7,c_2_48_9,c_2_46_11,c_2_44_13,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_7 : countSmart 3 57 7=37 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_7,c_2_48_9,c_2_46_11,c_2_44_13,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_9 : countSmart 3 57 9=27 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_9,c_2_46_11,c_2_44_13,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_11 : countSmart 3 57 11=19 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_11,c_2_44_13,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_13 : countSmart 3 57 13=12 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_13,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_15 : countSmart 3 57 15=7 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_15,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_17 : countSmart 3 57 17=3 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_17,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_57_19 : countSmart 3 57 19=1 := by
  rw [countSmart]
  have hf : (List.range (57/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_38_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_1 : countSmart 3 59 1=80 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_1,c_2_56_3,c_2_54_5,c_2_52_7,c_2_50_9,c_2_48_11,c_2_46_13,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_7 : countSmart 3 59 7=40 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_7,c_2_50_9,c_2_48_11,c_2_46_13,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_9 : countSmart 3 59 9=30 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_9,c_2_48_11,c_2_46_13,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_11 : countSmart 3 59 11=21 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_11,c_2_46_13,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_13 : countSmart 3 59 13=14 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_13,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_15 : countSmart 3 59 15=8 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_15,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_17 : countSmart 3 59 17=4 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_17,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_59_19 : countSmart 3 59 19=1 := by
  rw [countSmart]
  have hf : (List.range (59/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_40_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_7 : countSmart 3 61 7=44 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_7,c_2_52_9,c_2_50_11,c_2_48_13,c_2_46_15,c_2_44_17,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_9 : countSmart 3 61 9=33 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_9,c_2_50_11,c_2_48_13,c_2_46_15,c_2_44_17,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_11 : countSmart 3 61 11=24 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_11,c_2_48_13,c_2_46_15,c_2_44_17,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_13 : countSmart 3 61 13=16 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_13,c_2_46_15,c_2_44_17,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_15 : countSmart 3 61 15=10 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_15,c_2_44_17,c_2_42_19]
  <;> decide
end UpperCert
