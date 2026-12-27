module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6

/-! # UpperCount3_3: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_21 : countSmart 3 101 21=40 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_21,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_23 : countSmart 3 101 23=30 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_23,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_25 : countSmart 3 101 25=21 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_25,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_27 : countSmart 3 101 27=14 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_27,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_29 : countSmart 3 101 29=8 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_29,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_31 : countSmart 3 101 31=4 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_31,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_101_33 : countSmart 3 101 33=1 := by
  rw [countSmart]
  have hf : (List.range (101/3+1)).filter (fun a => decide (33≤a ∧ Odd a)) = [33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_68_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_3 : countSmart 3 103 3=208 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_100_3,c_2_98_5,c_2_96_7,c_2_94_9,c_2_92_11,c_2_90_13,c_2_88_15,c_2_86_17,c_2_84_19,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_13 : countSmart 3 103 13=102 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_13,c_2_88_15,c_2_86_17,c_2_84_19,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_15 : countSmart 3 103 15=85 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_15,c_2_86_17,c_2_84_19,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_17 : countSmart 3 103 17=70 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_17,c_2_84_19,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_19 : countSmart 3 103 19=56 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_19,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_21 : countSmart 3 103 21=44 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_21,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_23 : countSmart 3 103 23=33 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_23,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_25 : countSmart 3 103 25=24 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_25,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_27 : countSmart 3 103 27=16 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_27,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_29 : countSmart 3 103 29=10 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_29,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_31 : countSmart 3 103 31=5 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_72_31,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_103_33 : countSmart 3 103 33=2 := by
  rw [countSmart]
  have hf : (List.range (103/3+1)).filter (fun a => decide (33≤a ∧ Odd a)) = [33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_70_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_1 : countSmart 3 105 1=243 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_104_1,c_2_102_3,c_2_100_5,c_2_98_7,c_2_96_9,c_2_94_11,c_2_92_13,c_2_90_15,c_2_88_17,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_11 : countSmart 3 105 11=127 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_11,c_2_92_13,c_2_90_15,c_2_88_17,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_13 : countSmart 3 105 13=108 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_13,c_2_90_15,c_2_88_17,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_15 : countSmart 3 105 15=91 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_15,c_2_88_17,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_17 : countSmart 3 105 17=75 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_17,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_19 : countSmart 3 105 19=61 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_19,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_21 : countSmart 3 105 21=48 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_21,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_23 : countSmart 3 105 23=37 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_23,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_25 : countSmart 3 105 25=27 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_25,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_27 : countSmart 3 105 27=19 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_27,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_29 : countSmart 3 105 29=12 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_76_29,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_105_31 : countSmart 3 105 31=7 := by
  rw [countSmart]
  have hf : (List.range (105/3+1)).filter (fun a => decide (31≤a ∧ Odd a)) = [31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_74_31,c_2_72_33,c_2_70_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_11 : countSmart 3 107 11=133 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_11,c_2_94_13,c_2_92_15,c_2_90_17,c_2_88_19,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_13 : countSmart 3 107 13=114 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_13,c_2_92_15,c_2_90_17,c_2_88_19,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_15 : countSmart 3 107 15=96 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_15,c_2_90_17,c_2_88_19,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_17 : countSmart 3 107 17=80 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_17,c_2_88_19,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_19 : countSmart 3 107 19=65 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_19,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_21 : countSmart 3 107 21=52 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_21,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_23 : countSmart 3 107 23=40 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_23,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_25 : countSmart 3 107 25=30 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_25,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_27 : countSmart 3 107 27=21 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_80_27,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_107_29 : countSmart 3 107 29=14 := by
  rw [countSmart]
  have hf : (List.range (107/3+1)).filter (fun a => decide (29≤a ∧ Odd a)) = [29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_78_29,c_2_76_31,c_2_74_33,c_2_72_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_11 : countSmart 3 109 11=140 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_11,c_2_96_13,c_2_94_15,c_2_92_17,c_2_90_19,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_13 : countSmart 3 109 13=120 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_13,c_2_94_15,c_2_92_17,c_2_90_19,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_15 : countSmart 3 109 15=102 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_15,c_2_92_17,c_2_90_19,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_17 : countSmart 3 109 17=85 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_17,c_2_90_19,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_19 : countSmart 3 109 19=70 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_19,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_21 : countSmart 3 109 21=56 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_21,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_23 : countSmart 3 109 23=44 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_23,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_25 : countSmart 3 109 25=33 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_84_25,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_109_27 : countSmart 3 109 27=24 := by
  rw [countSmart]
  have hf : (List.range (109/3+1)).filter (fun a => decide (27≤a ∧ Odd a)) = [27, 29, 31, 33, 35] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_82_27,c_2_80_29,c_2_78_31,c_2_76_33,c_2_74_35]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_9 : countSmart 3 111 9=169 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_102_9,c_2_100_11,c_2_98_13,c_2_96_15,c_2_94_17,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_11 : countSmart 3 111 11=147 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_100_11,c_2_98_13,c_2_96_15,c_2_94_17,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_13 : countSmart 3 111 13=127 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_13,c_2_96_15,c_2_94_17,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_15 : countSmart 3 111 15=108 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_15,c_2_94_17,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_17 : countSmart 3 111 17=91 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_17,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_19 : countSmart 3 111 19=75 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_19,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_21 : countSmart 3 111 21=61 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_21,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_23 : countSmart 3 111 23=48 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_88_23,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_111_25 : countSmart 3 111 25=37 := by
  rw [countSmart]
  have hf : (List.range (111/3+1)).filter (fun a => decide (25≤a ∧ Odd a)) = [25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_86_25,c_2_84_27,c_2_82_29,c_2_80_31,c_2_78_33,c_2_76_35,c_2_74_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_9 : countSmart 3 113 9=176 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_104_9,c_2_102_11,c_2_100_13,c_2_98_15,c_2_96_17,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_11 : countSmart 3 113 11=154 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_102_11,c_2_100_13,c_2_98_15,c_2_96_17,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_13 : countSmart 3 113 13=133 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_100_13,c_2_98_15,c_2_96_17,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_15 : countSmart 3 113 15=114 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_15,c_2_96_17,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_17 : countSmart 3 113 17=96 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_17,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_19 : countSmart 3 113 19=80 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_19,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_21 : countSmart 3 113 21=65 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_92_21,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_113_23 : countSmart 3 113 23=52 := by
  rw [countSmart]
  have hf : (List.range (113/3+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_90_23,c_2_88_25,c_2_86_27,c_2_84_29,c_2_82_31,c_2_80_33,c_2_78_35,c_2_76_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_9 : countSmart 3 115 9=184 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_106_9,c_2_104_11,c_2_102_13,c_2_100_15,c_2_98_17,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_11 : countSmart 3 115 11=161 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_104_11,c_2_102_13,c_2_100_15,c_2_98_17,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_13 : countSmart 3 115 13=140 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_102_13,c_2_100_15,c_2_98_17,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_15 : countSmart 3 115 15=120 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_100_15,c_2_98_17,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_17 : countSmart 3 115 17=102 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_17,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_19 : countSmart 3 115 19=85 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_96_19,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_115_21 : countSmart 3 115 21=70 := by
  rw [countSmart]
  have hf : (List.range (115/3+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23, 25, 27, 29, 31, 33, 35, 37] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_94_21,c_2_92_23,c_2_90_25,c_2_88_27,c_2_86_29,c_2_84_31,c_2_82_33,c_2_80_35,c_2_78_37]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_7 : countSmart 3 117 7=217 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_110_7,c_2_108_9,c_2_106_11,c_2_104_13,c_2_102_15,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_9 : countSmart 3 117 9=192 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_108_9,c_2_106_11,c_2_104_13,c_2_102_15,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_11 : countSmart 3 117 11=169 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_106_11,c_2_104_13,c_2_102_15,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_13 : countSmart 3 117 13=147 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_104_13,c_2_102_15,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_15 : countSmart 3 117 15=127 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_102_15,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_17 : countSmart 3 117 17=108 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_100_17,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_117_19 : countSmart 3 117 19=91 := by
  rw [countSmart]
  have hf : (List.range (117/3+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_98_19,c_2_96_21,c_2_94_23,c_2_92_25,c_2_90_27,c_2_88_29,c_2_86_31,c_2_84_33,c_2_82_35,c_2_80_37,c_2_78_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_7 : countSmart 3 119 7=225 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_112_7,c_2_110_9,c_2_108_11,c_2_106_13,c_2_104_15,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_9 : countSmart 3 119 9=200 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_110_9,c_2_108_11,c_2_106_13,c_2_104_15,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_11 : countSmart 3 119 11=176 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_108_11,c_2_106_13,c_2_104_15,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_13 : countSmart 3 119 13=154 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_106_13,c_2_104_15,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_15 : countSmart 3 119 15=133 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_104_15,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_119_17 : countSmart 3 119 17=114 := by
  rw [countSmart]
  have hf : (List.range (119/3+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_102_17,c_2_100_19,c_2_98_21,c_2_96_23,c_2_94_25,c_2_92_27,c_2_90_29,c_2_88_31,c_2_86_33,c_2_84_35,c_2_82_37,c_2_80_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_121_7 : countSmart 3 121 7=234 := by
  rw [countSmart]
  have hf : (List.range (121/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_114_7,c_2_112_9,c_2_110_11,c_2_108_13,c_2_106_15,c_2_104_17,c_2_102_19,c_2_100_21,c_2_98_23,c_2_96_25,c_2_94_27,c_2_92_29,c_2_90_31,c_2_88_33,c_2_86_35,c_2_84_37,c_2_82_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_121_9 : countSmart 3 121 9=208 := by
  rw [countSmart]
  have hf : (List.range (121/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_112_9,c_2_110_11,c_2_108_13,c_2_106_15,c_2_104_17,c_2_102_19,c_2_100_21,c_2_98_23,c_2_96_25,c_2_94_27,c_2_92_29,c_2_90_31,c_2_88_33,c_2_86_35,c_2_84_37,c_2_82_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_121_11 : countSmart 3 121 11=184 := by
  rw [countSmart]
  have hf : (List.range (121/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_110_11,c_2_108_13,c_2_106_15,c_2_104_17,c_2_102_19,c_2_100_21,c_2_98_23,c_2_96_25,c_2_94_27,c_2_92_29,c_2_90_31,c_2_88_33,c_2_86_35,c_2_84_37,c_2_82_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_121_13 : countSmart 3 121 13=161 := by
  rw [countSmart]
  have hf : (List.range (121/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_108_13,c_2_106_15,c_2_104_17,c_2_102_19,c_2_100_21,c_2_98_23,c_2_96_25,c_2_94_27,c_2_92_29,c_2_90_31,c_2_88_33,c_2_86_35,c_2_84_37,c_2_82_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_121_15 : countSmart 3 121 15=140 := by
  rw [countSmart]
  have hf : (List.range (121/3+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_106_15,c_2_104_17,c_2_102_19,c_2_100_21,c_2_98_23,c_2_96_25,c_2_94_27,c_2_92_29,c_2_90_31,c_2_88_33,c_2_86_35,c_2_84_37,c_2_82_39]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_123_5 : countSmart 3 123 5=271 := by
  rw [countSmart]
  have hf : (List.range (123/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_118_5,c_2_116_7,c_2_114_9,c_2_112_11,c_2_110_13,c_2_108_15,c_2_106_17,c_2_104_19,c_2_102_21,c_2_100_23,c_2_98_25,c_2_96_27,c_2_94_29,c_2_92_31,c_2_90_33,c_2_88_35,c_2_86_37,c_2_84_39,c_2_82_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_123_7 : countSmart 3 123 7=243 := by
  rw [countSmart]
  have hf : (List.range (123/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_116_7,c_2_114_9,c_2_112_11,c_2_110_13,c_2_108_15,c_2_106_17,c_2_104_19,c_2_102_21,c_2_100_23,c_2_98_25,c_2_96_27,c_2_94_29,c_2_92_31,c_2_90_33,c_2_88_35,c_2_86_37,c_2_84_39,c_2_82_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_123_9 : countSmart 3 123 9=217 := by
  rw [countSmart]
  have hf : (List.range (123/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_114_9,c_2_112_11,c_2_110_13,c_2_108_15,c_2_106_17,c_2_104_19,c_2_102_21,c_2_100_23,c_2_98_25,c_2_96_27,c_2_94_29,c_2_92_31,c_2_90_33,c_2_88_35,c_2_86_37,c_2_84_39,c_2_82_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_123_11 : countSmart 3 123 11=192 := by
  rw [countSmart]
  have hf : (List.range (123/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_112_11,c_2_110_13,c_2_108_15,c_2_106_17,c_2_104_19,c_2_102_21,c_2_100_23,c_2_98_25,c_2_96_27,c_2_94_29,c_2_92_31,c_2_90_33,c_2_88_35,c_2_86_37,c_2_84_39,c_2_82_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_123_13 : countSmart 3 123 13=169 := by
  rw [countSmart]
  have hf : (List.range (123/3+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_110_13,c_2_108_15,c_2_106_17,c_2_104_19,c_2_102_21,c_2_100_23,c_2_98_25,c_2_96_27,c_2_94_29,c_2_92_31,c_2_90_33,c_2_88_35,c_2_86_37,c_2_84_39,c_2_82_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_125_5 : countSmart 3 125 5=280 := by
  rw [countSmart]
  have hf : (List.range (125/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_120_5,c_2_118_7,c_2_116_9,c_2_114_11,c_2_112_13,c_2_110_15,c_2_108_17,c_2_106_19,c_2_104_21,c_2_102_23,c_2_100_25,c_2_98_27,c_2_96_29,c_2_94_31,c_2_92_33,c_2_90_35,c_2_88_37,c_2_86_39,c_2_84_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_125_7 : countSmart 3 125 7=252 := by
  rw [countSmart]
  have hf : (List.range (125/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_118_7,c_2_116_9,c_2_114_11,c_2_112_13,c_2_110_15,c_2_108_17,c_2_106_19,c_2_104_21,c_2_102_23,c_2_100_25,c_2_98_27,c_2_96_29,c_2_94_31,c_2_92_33,c_2_90_35,c_2_88_37,c_2_86_39,c_2_84_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_125_9 : countSmart 3 125 9=225 := by
  rw [countSmart]
  have hf : (List.range (125/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_116_9,c_2_114_11,c_2_112_13,c_2_110_15,c_2_108_17,c_2_106_19,c_2_104_21,c_2_102_23,c_2_100_25,c_2_98_27,c_2_96_29,c_2_94_31,c_2_92_33,c_2_90_35,c_2_88_37,c_2_86_39,c_2_84_41]
  <;> decide
end UpperCert
