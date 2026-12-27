module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6

/-! # UpperCount3_1: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_17 : countSmart 3 61 17=5 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_17,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_61_19 : countSmart 3 61 19=2 := by
  rw [countSmart]
  have hf : (List.range (61/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_5 : countSmart 3 63 5=61 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_5,c_2_56_7,c_2_54_9,c_2_52_11,c_2_50_13,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_7 : countSmart 3 63 7=48 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_7,c_2_54_9,c_2_52_11,c_2_50_13,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_9 : countSmart 3 63 9=37 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_9,c_2_52_11,c_2_50_13,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_11 : countSmart 3 63 11=27 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_11,c_2_50_13,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_13 : countSmart 3 63 13=19 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_13,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_15 : countSmart 3 63 15=12 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_15,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_17 : countSmart 3 63 17=7 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_17,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_19 : countSmart 3 63 19=3 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_19,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_63_21 : countSmart 3 63 21=1 := by
  rw [countSmart]
  have hf : (List.range (63/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_42_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_5 : countSmart 3 65 5=65 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_5,c_2_58_7,c_2_56_9,c_2_54_11,c_2_52_13,c_2_50_15,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_7 : countSmart 3 65 7=52 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_7,c_2_56_9,c_2_54_11,c_2_52_13,c_2_50_15,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_9 : countSmart 3 65 9=40 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_9,c_2_54_11,c_2_52_13,c_2_50_15,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_11 : countSmart 3 65 11=30 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_11,c_2_52_13,c_2_50_15,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_15 : countSmart 3 65 15=14 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_15,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_17 : countSmart 3 65 17=8 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_17,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_19 : countSmart 3 65 19=4 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_19,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_65_21 : countSmart 3 65 21=1 := by
  rw [countSmart]
  have hf : (List.range (65/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_44_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_5 : countSmart 3 67 5=70 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_5,c_2_60_7,c_2_58_9,c_2_56_11,c_2_54_13,c_2_52_15,c_2_50_17,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_7 : countSmart 3 67 7=56 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_7,c_2_58_9,c_2_56_11,c_2_54_13,c_2_52_15,c_2_50_17,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_9 : countSmart 3 67 9=44 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_9,c_2_56_11,c_2_54_13,c_2_52_15,c_2_50_17,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_15 : countSmart 3 67 15=16 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_15,c_2_50_17,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_17 : countSmart 3 67 17=10 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_17,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_19 : countSmart 3 67 19=5 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_19,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_67_21 : countSmart 3 67 21=2 := by
  rw [countSmart]
  have hf : (List.range (67/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_3 : countSmart 3 69 3=91 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_3,c_2_64_5,c_2_62_7,c_2_60_9,c_2_58_11,c_2_56_13,c_2_54_15,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_5 : countSmart 3 69 5=75 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_5,c_2_62_7,c_2_60_9,c_2_58_11,c_2_56_13,c_2_54_15,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_7 : countSmart 3 69 7=61 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_7,c_2_60_9,c_2_58_11,c_2_56_13,c_2_54_15,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_13 : countSmart 3 69 13=27 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_13,c_2_54_15,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_15 : countSmart 3 69 15=19 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_15,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_17 : countSmart 3 69 17=12 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_17,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_19 : countSmart 3 69 19=7 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_19,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_21 : countSmart 3 69 21=3 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_21,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_69_23 : countSmart 3 69 23=1 := by
  rw [countSmart]
  have hf : (List.range (69/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_46_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_3 : countSmart 3 71 3=96 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_3,c_2_66_5,c_2_64_7,c_2_62_9,c_2_60_11,c_2_58_13,c_2_56_15,c_2_54_17,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_5 : countSmart 3 71 5=80 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_5,c_2_64_7,c_2_62_9,c_2_60_11,c_2_58_13,c_2_56_15,c_2_54_17,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_13 : countSmart 3 71 13=30 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_13,c_2_56_15,c_2_54_17,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_15 : countSmart 3 71 15=21 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_15,c_2_54_17,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_17 : countSmart 3 71 17=14 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_17,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_19 : countSmart 3 71 19=8 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_19,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_21 : countSmart 3 71 21=4 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_21,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_71_23 : countSmart 3 71 23=1 := by
  rw [countSmart]
  have hf : (List.range (71/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_48_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_3 : countSmart 3 73 3=102 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_3,c_2_68_5,c_2_66_7,c_2_64_9,c_2_62_11,c_2_60_13,c_2_58_15,c_2_56_17,c_2_54_19,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_13 : countSmart 3 73 13=33 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_13,c_2_58_15,c_2_56_17,c_2_54_19,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_15 : countSmart 3 73 15=24 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_15,c_2_56_17,c_2_54_19,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_17 : countSmart 3 73 17=16 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_17,c_2_54_19,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_19 : countSmart 3 73 19=10 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_19,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_21 : countSmart 3 73 21=5 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_21,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_73_23 : countSmart 3 73 23=2 := by
  rw [countSmart]
  have hf : (List.range (73/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_1 : countSmart 3 75 1=127 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_1,c_2_72_3,c_2_70_5,c_2_68_7,c_2_66_9,c_2_64_11,c_2_62_13,c_2_60_15,c_2_58_17,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_11 : countSmart 3 75 11=48 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_11,c_2_62_13,c_2_60_15,c_2_58_17,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_13 : countSmart 3 75 13=37 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_13,c_2_60_15,c_2_58_17,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_15 : countSmart 3 75 15=27 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_15,c_2_58_17,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_17 : countSmart 3 75 17=19 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_17,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_19 : countSmart 3 75 19=12 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_19,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_21 : countSmart 3 75 21=7 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_21,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_23 : countSmart 3 75 23=3 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_23,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_75_25 : countSmart 3 75 25=1 := by
  rw [countSmart]
  have hf : (List.range (75/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_50_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_11 : countSmart 3 77 11=52 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_11,c_2_64_13,c_2_62_15,c_2_60_17,c_2_58_19,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_13 : countSmart 3 77 13=40 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_13,c_2_62_15,c_2_60_17,c_2_58_19,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_15 : countSmart 3 77 15=30 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_15,c_2_60_17,c_2_58_19,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_17 : countSmart 3 77 17=21 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_17,c_2_58_19,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_19 : countSmart 3 77 19=14 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_19,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_21 : countSmart 3 77 21=8 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_21,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_23 : countSmart 3 77 23=4 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_23,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_77_25 : countSmart 3 77 25=1 := by
  rw [countSmart]
  have hf : (List.range (77/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_52_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_11 : countSmart 3 79 11=56 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_11,c_2_66_13,c_2_64_15,c_2_62_17,c_2_60_19,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_13 : countSmart 3 79 13=44 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_13,c_2_64_15,c_2_62_17,c_2_60_19,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_15 : countSmart 3 79 15=33 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_15,c_2_62_17,c_2_60_19,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_17 : countSmart 3 79 17=24 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_17,c_2_60_19,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_19 : countSmart 3 79 19=16 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_19,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_21 : countSmart 3 79 21=10 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_21,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_23 : countSmart 3 79 23=5 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_23,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_79_25 : countSmart 3 79 25=2 := by
  rw [countSmart]
  have hf : (List.range (79/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_9 : countSmart 3 81 9=75 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_9,c_2_70_11,c_2_68_13,c_2_66_15,c_2_64_17,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_11 : countSmart 3 81 11=61 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_11,c_2_68_13,c_2_66_15,c_2_64_17,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_13 : countSmart 3 81 13=48 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_13,c_2_66_15,c_2_64_17,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_15 : countSmart 3 81 15=37 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_15,c_2_64_17,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_17 : countSmart 3 81 17=27 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_17,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_19 : countSmart 3 81 19=19 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_19,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_21 : countSmart 3 81 21=12 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_21,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_23 : countSmart 3 81 23=7 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_23,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_25 : countSmart 3 81 25=3 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_25,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_81_27 : countSmart 3 81 27=1 := by
  rw [countSmart]
  have hf : (List.range (81/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_54_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_9 : countSmart 3 83 9=80 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_9,c_2_72_11,c_2_70_13,c_2_68_15,c_2_66_17,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_11 : countSmart 3 83 11=65 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_11,c_2_70_13,c_2_68_15,c_2_66_17,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_13 : countSmart 3 83 13=52 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_13,c_2_68_15,c_2_66_17,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_15 : countSmart 3 83 15=40 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_15,c_2_66_17,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_17 : countSmart 3 83 17=30 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_66_17,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_19 : countSmart 3 83 19=21 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_64_19,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_21 : countSmart 3 83 21=14 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_62_21,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_23 : countSmart 3 83 23=8 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_60_23,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_25 : countSmart 3 83 25=4 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_58_25,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_83_27 : countSmart 3 83 27=1 := by
  rw [countSmart]
  have hf : (List.range (83/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_56_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_9 : countSmart 3 85 9=85 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_9,c_2_74_11,c_2_72_13,c_2_70_15,c_2_68_17,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_11 : countSmart 3 85 11=70 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_11,c_2_72_13,c_2_70_15,c_2_68_17,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_13 : countSmart 3 85 13=56 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_13,c_2_70_15,c_2_68_17,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_15 : countSmart 3 85 15=44 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_15,c_2_68_17,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_85_17 : countSmart 3 85 17=33 := by
  rw [countSmart]
  have hf : (List.range (85/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_17,c_2_66_19,c_2_64_21,c_2_62_23,c_2_60_25,c_2_58_27]
  <;> decide
end UpperCert
