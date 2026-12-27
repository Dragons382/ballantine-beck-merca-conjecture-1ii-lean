module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6
public import UpperCount3_0
public import UpperCount3_1
public import UpperCount3_2
public import UpperCount3_3
public import UpperCount3_4

/-! # UpperCount4_0: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_36_7 : countSmart 4 36 7=5 := by
  rw [countSmart]
  have hf : (List.range (36/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_29_7,c_3_27_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_36_9 : countSmart 4 36 9=1 := by
  rw [countSmart]
  have hf : (List.range (36/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_27_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_38_7 : countSmart 4 38 7=6 := by
  rw [countSmart]
  have hf : (List.range (38/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_31_7,c_3_29_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_38_9 : countSmart 4 38 9=1 := by
  rw [countSmart]
  have hf : (List.range (38/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_29_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_40_5 : countSmart 4 40 5=23 := by
  rw [countSmart]
  have hf : (List.range (40/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_35_5,c_3_33_7,c_3_31_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_40_7 : countSmart 4 40 7=9 := by
  rw [countSmart]
  have hf : (List.range (40/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_33_7,c_3_31_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_40_9 : countSmart 4 40 9=2 := by
  rw [countSmart]
  have hf : (List.range (40/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_31_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_42_5 : countSmart 4 42 5=27 := by
  rw [countSmart]
  have hf : (List.range (42/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_37_5,c_3_35_7,c_3_33_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_42_7 : countSmart 4 42 7=11 := by
  rw [countSmart]
  have hf : (List.range (42/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_35_7,c_3_33_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_42_9 : countSmart 4 42 9=3 := by
  rw [countSmart]
  have hf : (List.range (42/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_33_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_44_3 : countSmart 4 44 3=64 := by
  rw [countSmart]
  have hf : (List.range (44/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_41_3,c_3_39_5,c_3_37_7,c_3_35_9,c_3_33_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_44_5 : countSmart 4 44 5=34 := by
  rw [countSmart]
  have hf : (List.range (44/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_39_5,c_3_37_7,c_3_35_9,c_3_33_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_44_7 : countSmart 4 44 7=15 := by
  rw [countSmart]
  have hf : (List.range (44/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_37_7,c_3_35_9,c_3_33_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_44_9 : countSmart 4 44 9=5 := by
  rw [countSmart]
  have hf : (List.range (44/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_35_9,c_3_33_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_44_11 : countSmart 4 44 11=1 := by
  rw [countSmart]
  have hf : (List.range (44/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_33_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_46_3 : countSmart 4 46 3=72 := by
  rw [countSmart]
  have hf : (List.range (46/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_43_3,c_3_41_5,c_3_39_7,c_3_37_9,c_3_35_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_46_5 : countSmart 4 46 5=39 := by
  rw [countSmart]
  have hf : (List.range (46/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_41_5,c_3_39_7,c_3_37_9,c_3_35_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_46_7 : countSmart 4 46 7=18 := by
  rw [countSmart]
  have hf : (List.range (46/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_39_7,c_3_37_9,c_3_35_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_46_9 : countSmart 4 46 9=6 := by
  rw [countSmart]
  have hf : (List.range (46/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_37_9,c_3_35_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_46_11 : countSmart 4 46 11=1 := by
  rw [countSmart]
  have hf : (List.range (46/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_35_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_1 : countSmart 4 48 1=136 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_1,c_3_45_3,c_3_43_5,c_3_41_7,c_3_39_9,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_3 : countSmart 4 48 3=84 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_45_3,c_3_43_5,c_3_41_7,c_3_39_9,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_5 : countSmart 4 48 5=47 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_43_5,c_3_41_7,c_3_39_9,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_7 : countSmart 4 48 7=23 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_41_7,c_3_39_9,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_9 : countSmart 4 48 9=9 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_39_9,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_48_11 : countSmart 4 48 11=2 := by
  rw [countSmart]
  have hf : (List.range (48/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_37_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_50_3 : countSmart 4 50 3=94 := by
  rw [countSmart]
  have hf : (List.range (50/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_3,c_3_45_5,c_3_43_7,c_3_41_9,c_3_39_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_50_7 : countSmart 4 50 7=27 := by
  rw [countSmart]
  have hf : (List.range (50/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_43_7,c_3_41_9,c_3_39_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_50_9 : countSmart 4 50 9=11 := by
  rw [countSmart]
  have hf : (List.range (50/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_41_9,c_3_39_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_50_11 : countSmart 4 50 11=3 := by
  rw [countSmart]
  have hf : (List.range (50/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_39_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_52_1 : countSmart 4 52 1=169 := by
  rw [countSmart]
  have hf : (List.range (52/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_51_1,c_3_49_3,c_3_47_5,c_3_45_7,c_3_43_9,c_3_41_11,c_3_39_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_52_5 : countSmart 4 52 5=64 := by
  rw [countSmart]
  have hf : (List.range (52/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_5,c_3_45_7,c_3_43_9,c_3_41_11,c_3_39_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_52_7 : countSmart 4 52 7=34 := by
  rw [countSmart]
  have hf : (List.range (52/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_45_7,c_3_43_9,c_3_41_11,c_3_39_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_52_9 : countSmart 4 52 9=15 := by
  rw [countSmart]
  have hf : (List.range (52/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_43_9,c_3_41_11,c_3_39_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_52_13 : countSmart 4 52 13=1 := by
  rw [countSmart]
  have hf : (List.range (52/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_39_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_54_5 : countSmart 4 54 5=72 := by
  rw [countSmart]
  have hf : (List.range (54/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_49_5,c_3_47_7,c_3_45_9,c_3_43_11,c_3_41_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_54_7 : countSmart 4 54 7=39 := by
  rw [countSmart]
  have hf : (List.range (54/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_7,c_3_45_9,c_3_43_11,c_3_41_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_54_13 : countSmart 4 54 13=1 := by
  rw [countSmart]
  have hf : (List.range (54/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_41_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_56_3 : countSmart 4 56 3=136 := by
  rw [countSmart]
  have hf : (List.range (56/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_53_3,c_3_51_5,c_3_49_7,c_3_47_9,c_3_45_11,c_3_43_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_56_5 : countSmart 4 56 5=84 := by
  rw [countSmart]
  have hf : (List.range (56/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_51_5,c_3_49_7,c_3_47_9,c_3_45_11,c_3_43_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_56_11 : countSmart 4 56 11=9 := by
  rw [countSmart]
  have hf : (List.range (56/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_45_11,c_3_43_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_56_13 : countSmart 4 56 13=2 := by
  rw [countSmart]
  have hf : (List.range (56/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_43_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_58_3 : countSmart 4 58 3=150 := by
  rw [countSmart]
  have hf : (List.range (58/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_55_3,c_3_53_5,c_3_51_7,c_3_49_9,c_3_47_11,c_3_45_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_58_11 : countSmart 4 58 11=11 := by
  rw [countSmart]
  have hf : (List.range (58/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_11,c_3_45_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_58_13 : countSmart 4 58 13=3 := by
  rw [countSmart]
  have hf : (List.range (58/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_45_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_60_1 : countSmart 4 60 1=249 := by
  rw [countSmart]
  have hf : (List.range (60/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_59_1,c_3_57_3,c_3_55_5,c_3_53_7,c_3_51_9,c_3_49_11,c_3_47_13,c_3_45_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_60_9 : countSmart 4 60 9=34 := by
  rw [countSmart]
  have hf : (List.range (60/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_51_9,c_3_49_11,c_3_47_13,c_3_45_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_60_11 : countSmart 4 60 11=15 := by
  rw [countSmart]
  have hf : (List.range (60/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_49_11,c_3_47_13,c_3_45_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_60_13 : countSmart 4 60 13=5 := by
  rw [countSmart]
  have hf : (List.range (60/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_13,c_3_45_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_60_15 : countSmart 4 60 15=1 := by
  rw [countSmart]
  have hf : (List.range (60/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_45_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_62_9 : countSmart 4 62 9=39 := by
  rw [countSmart]
  have hf : (List.range (62/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_53_9,c_3_51_11,c_3_49_13,c_3_47_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_62_11 : countSmart 4 62 11=18 := by
  rw [countSmart]
  have hf : (List.range (62/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_51_11,c_3_49_13,c_3_47_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_62_13 : countSmart 4 62 13=6 := by
  rw [countSmart]
  have hf : (List.range (62/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_49_13,c_3_47_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_62_15 : countSmart 4 62 15=1 := by
  rw [countSmart]
  have hf : (List.range (62/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_47_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_64_7 : countSmart 4 64 7=84 := by
  rw [countSmart]
  have hf : (List.range (64/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_57_7,c_3_55_9,c_3_53_11,c_3_51_13,c_3_49_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_64_9 : countSmart 4 64 9=47 := by
  rw [countSmart]
  have hf : (List.range (64/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_55_9,c_3_53_11,c_3_51_13,c_3_49_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_64_11 : countSmart 4 64 11=23 := by
  rw [countSmart]
  have hf : (List.range (64/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_53_11,c_3_51_13,c_3_49_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_64_13 : countSmart 4 64 13=9 := by
  rw [countSmart]
  have hf : (List.range (64/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_51_13,c_3_49_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_66_7 : countSmart 4 66 7=94 := by
  rw [countSmart]
  have hf : (List.range (66/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_59_7,c_3_57_9,c_3_55_11,c_3_53_13,c_3_51_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_66_9 : countSmart 4 66 9=54 := by
  rw [countSmart]
  have hf : (List.range (66/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_57_9,c_3_55_11,c_3_53_13,c_3_51_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_66_11 : countSmart 4 66 11=27 := by
  rw [countSmart]
  have hf : (List.range (66/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_55_11,c_3_53_13,c_3_51_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_68_5 : countSmart 4 68 5=169 := by
  rw [countSmart]
  have hf : (List.range (68/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_5,c_3_61_7,c_3_59_9,c_3_57_11,c_3_55_13,c_3_53_15,c_3_51_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_68_7 : countSmart 4 68 7=108 := by
  rw [countSmart]
  have hf : (List.range (68/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_61_7,c_3_59_9,c_3_57_11,c_3_55_13,c_3_53_15,c_3_51_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_68_9 : countSmart 4 68 9=64 := by
  rw [countSmart]
  have hf : (List.range (68/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_59_9,c_3_57_11,c_3_55_13,c_3_53_15,c_3_51_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_70_5 : countSmart 4 70 5=185 := by
  rw [countSmart]
  have hf : (List.range (70/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_65_5,c_3_63_7,c_3_61_9,c_3_59_11,c_3_57_13,c_3_55_15,c_3_53_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_70_7 : countSmart 4 70 7=120 := by
  rw [countSmart]
  have hf : (List.range (70/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_7,c_3_61_9,c_3_59_11,c_3_57_13,c_3_55_15,c_3_53_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_72_3 : countSmart 4 72 3=297 := by
  rw [countSmart]
  have hf : (List.range (72/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_3,c_3_67_5,c_3_65_7,c_3_63_9,c_3_61_11,c_3_59_13,c_3_57_15,c_3_55_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_72_5 : countSmart 4 72 5=206 := by
  rw [countSmart]
  have hf : (List.range (72/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_67_5,c_3_65_7,c_3_63_9,c_3_61_11,c_3_59_13,c_3_57_15,c_3_55_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_74_3 : countSmart 4 74 3=321 := by
  rw [countSmart]
  have hf : (List.range (74/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_71_3,c_3_69_5,c_3_67_7,c_3_65_9,c_3_63_11,c_3_61_13,c_3_59_15,c_3_57_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_74_17 : countSmart 4 74 17=3 := by
  rw [countSmart]
  have hf : (List.range (74/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_57_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_76_1 : countSmart 4 76 1=478 := by
  rw [countSmart]
  have hf : (List.range (76/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_1,c_3_73_3,c_3_71_5,c_3_69_7,c_3_67_9,c_3_65_11,c_3_63_13,c_3_61_15,c_3_59_17,c_3_57_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_76_17 : countSmart 4 76 17=5 := by
  rw [countSmart]
  have hf : (List.range (76/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_59_17,c_3_57_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_76_19 : countSmart 4 76 19=1 := by
  rw [countSmart]
  have hf : (List.range (76/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_57_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_78_15 : countSmart 4 78 15=18 := by
  rw [countSmart]
  have hf : (List.range (78/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_15,c_3_61_17,c_3_59_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_78_17 : countSmart 4 78 17=6 := by
  rw [countSmart]
  have hf : (List.range (78/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_61_17,c_3_59_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_78_19 : countSmart 4 78 19=1 := by
  rw [countSmart]
  have hf : (List.range (78/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_59_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_80_15 : countSmart 4 80 15=23 := by
  rw [countSmart]
  have hf : (List.range (80/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_65_15,c_3_63_17,c_3_61_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_80_17 : countSmart 4 80 17=9 := by
  rw [countSmart]
  have hf : (List.range (80/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_17,c_3_61_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_80_19 : countSmart 4 80 19=2 := by
  rw [countSmart]
  have hf : (List.range (80/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_61_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_82_13 : countSmart 4 82 13=54 := by
  rw [countSmart]
  have hf : (List.range (82/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_13,c_3_67_15,c_3_65_17,c_3_63_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_82_15 : countSmart 4 82 15=27 := by
  rw [countSmart]
  have hf : (List.range (82/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_67_15,c_3_65_17,c_3_63_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_82_17 : countSmart 4 82 17=11 := by
  rw [countSmart]
  have hf : (List.range (82/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_65_17,c_3_63_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_82_19 : countSmart 4 82 19=3 := by
  rw [countSmart]
  have hf : (List.range (82/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_84_13 : countSmart 4 84 13=64 := by
  rw [countSmart]
  have hf : (List.range (84/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_71_13,c_3_69_15,c_3_67_17,c_3_65_19,c_3_63_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_84_15 : countSmart 4 84 15=34 := by
  rw [countSmart]
  have hf : (List.range (84/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_15,c_3_67_17,c_3_65_19,c_3_63_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_84_17 : countSmart 4 84 17=15 := by
  rw [countSmart]
  have hf : (List.range (84/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_67_17,c_3_65_19,c_3_63_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_84_19 : countSmart 4 84 19=5 := by
  rw [countSmart]
  have hf : (List.range (84/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_65_19,c_3_63_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_84_21 : countSmart 4 84 21=1 := by
  rw [countSmart]
  have hf : (List.range (84/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_63_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_11 : countSmart 4 86 11=120 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_11,c_3_73_13,c_3_71_15,c_3_69_17,c_3_67_19,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_13 : countSmart 4 86 13=72 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_73_13,c_3_71_15,c_3_69_17,c_3_67_19,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_15 : countSmart 4 86 15=39 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_71_15,c_3_69_17,c_3_67_19,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_17 : countSmart 4 86 17=18 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_17,c_3_67_19,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_19 : countSmart 4 86 19=6 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_67_19,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_86_21 : countSmart 4 86 21=1 := by
  rw [countSmart]
  have hf : (List.range (86/4+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_65_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_88_11 : countSmart 4 88 11=136 := by
  rw [countSmart]
  have hf : (List.range (88/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_77_11,c_3_75_13,c_3_73_15,c_3_71_17,c_3_69_19,c_3_67_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_88_13 : countSmart 4 88 13=84 := by
  rw [countSmart]
  have hf : (List.range (88/4+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_75_13,c_3_73_15,c_3_71_17,c_3_69_19,c_3_67_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_88_15 : countSmart 4 88 15=47 := by
  rw [countSmart]
  have hf : (List.range (88/4+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_73_15,c_3_71_17,c_3_69_19,c_3_67_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_88_17 : countSmart 4 88 17=23 := by
  rw [countSmart]
  have hf : (List.range (88/4+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_71_17,c_3_69_19,c_3_67_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_88_19 : countSmart 4 88 19=9 := by
  rw [countSmart]
  have hf : (List.range (88/4+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_69_19,c_3_67_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_90_9 : countSmart 4 90 9=225 := by
  rw [countSmart]
  have hf : (List.range (90/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_81_9,c_3_79_11,c_3_77_13,c_3_75_15,c_3_73_17,c_3_71_19,c_3_69_21]
  <;> decide
end UpperCert
