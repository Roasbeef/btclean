import BtcLean.Impl.ISA.RV64.CoreSecp.FieldMultiply
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldNormalize
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldSqrt
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Lift
import BtcLean.Impl.ISA.Secp.Program

/-!
  # The point from its x coordinate in Core on RV64

  Checked claims:
  * The linked function `secp256k1_ge_set_xo_var` computes `liftXWithParity`: it returns 1 and the
    point, or 0 if no point has this coordinate.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1

set_option maxRecDepth 100000

/-- The function `secp256k1_ge_set_xo_var`. -/
def geSetXoVar : Function where
  entry := 0x6ab938
  number := 28
  objects := [{ reg := 10, words := 10, tail := 4, full := true, read := false, written := true },
    { reg := 11, words := 5, read := true, written := false }]
  scalars := [12]
  sp := 2
  frame := 108
  result := some 10
  kept := saved
  code := geSetXoVarCode
  pools := [⟨0, 0x9b9c20, [.const 0x3ffffbfffff0bc]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [feMulInner.toCallee, feMulInnerSame.toCallee, feSqrInner.toCallee,
    feSqrInnerSame.toCallee, feSqrt.toCallee, feImplNormalizeVar.toCallee]
  joins := [(6994354, 6994410)]

read_function geSetXoVar 4000

private def setXoLinks : List Link :=
  [.sqr (five 0) (five 6),
    .mul (five 0) (five 6) (five 11),
    .line (nodes [16, 12, 13, 14, 15]) [(1, five 11), (7, one)],
    .call 9 (nodes [16, 12, 13, 14, 15]) 0 (five 17),
    .call 9 (nodes [16, 12, 13, 14, 15]) 5 [.node 22],
    .normal 3 (five 17) (five 23),
    .line (nodes [30, 31, 32, 34, 33]) [(-1, five 23)],
    .pick (.node 29) (five 23) (nodes [30, 31, 32, 34, 33]) (five 37)]

private theorem setXoOuts :
    geSetXoVar.extract.outs = five 0 ++ five 37 ++ [.const 0, .node 22] := by decide +kernel

private theorem setXoSteps : Extract.programmed geSetXoVar.extract (magnitude 1 ++ [1]) 41
    setXoLinks [(nodes [16, 12, 13, 14, 15], magnitude 8), (five 37, magnitude 3)] []
    [⟨9, magnitude 8, magnitude 1 ++ [1]⟩] = true := by decide +kernel

private theorem setXoParity :
    operationAt geSetXoVar.extract.ops 41 28 = some (.binary .and (.node 23) (.const 1)) ∧
      operationAt geSetXoVar.extract.ops 41 29 = some (.binary .equal (.node 28) (.node 5)) := by
  decide +kernel

/-- The function lifts an x coordinate to a point. -/
theorem geSetXoVar_lifts {F : Calls} (calls : FieldCalls F) (root : TakesRoot (F 9)) :
    LiftsX (geSetXoVar.extract.eval F) := by
  intro a fit
  obtain ⟨w, trace, steps, bound, -⟩ :=
    Extract.program setXoSteps calls fit (List.forall_mem_singleton.mpr root.kept)
  have size : a.length = 6 := fit.length_eq
  have result := trace.result
  rw [Extract.result, setXoOuts] at result
  have point : Secp.row (geSetXoVar.extract.eval F) 11 a =
      (five 0).map (·.of w) ++ (five 37).map (·.of w) ++ [0] := congrArg (List.take 11) result
  have flag : geSetXoVar.extract.eval F a 11 = w 22 := congrArg (·.getD 11 0) result
  have square := steps _ (.head _)
  have product := steps _ (.tail _ (.head _))
  have sum := steps _ (.tail _ (.tail _ (.head _)))
  have taken := steps _ (.tail _ (.tail _ (.tail _ (.head _))))
  have found := steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have reduced := steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have negated := steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have chosen :=
    steps _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  simp only [Link.Holds] at square product sum taken found reduced negated chosen
  have low : element (a.take 5) % fieldPrime < fieldPrime :=
    Nat.mod_lt _ fieldPrime_pos
  have base : ((element (a.take 5) % fieldPrime : Nat) : Fp) = field w (five 0) := by
    have := coordinate_argument trace (k := 0) (by omega)
    rw [coordinate, List.drop_zero] at this
    rwa [ZMod.natCast_mod]
  have unit : field w one = 1 := by
    change ((1 : Nat) : Fp) = 1
    exact Nat.cast_one
  have cube : field w (nodes [16, 12, 13, 14, 15]) = field w (five 0) ^ 3 + 7 := by
    rw [sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      Int.cast_ofNat, unit, product, square]
    ring
  have within : Within ((nodes [16, 12, 13, 14, 15]).map (·.of w)) (magnitude 8) :=
    bound _ (.head _)
  obtain ⟨value, answer⟩ := root.lifts within cube
  have rootWords : (five 17).map (·.of w) =
      Secp.row (F 9) 5 ((nodes [16, 12, 13, 14, 15]).map (·.of w)) := by
    rw [taken, Secp.row, List.range_eq_range']
    rfl
  have is_ : w 22 = F 9 ((nodes [16, 12, 13, 14, 15]).map (·.of w)) 5 :=
    List.head_eq_of_cons_eq found
  have y : field w (five 23) = liftRoot (field w (five 0)) := by
    rw [reduced.1, field, rootWords]
    exact value
  have canonical : element ((five 23).map (·.of w)) = (liftRoot (field w (five 0))).val := by
    rw [← y, field, ZMod.val_natCast_of_lt reduced.2]
  have parity : (liftRoot (field w (five 0))).val % 2 = (w 23).toNat % 2 := by
    rw [← canonical]
    change ((w 23).toNat + 2 ^ 52 * element [w 24, w 25, w 26, w 27]) % 2 = _
    omega
  have odd : w 5 = a.getD 5 0 := trace.arg 5 (by omega)
  have parities : a.getD 5 0 = 0 ∨ a.getD 5 0 = 1 := by
    have h : (a.getD 5 0).toNat ≤ 1 := of_getD fit (k := 5) (b := 1) rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  have masked : w 28 = w 23 &&& 1 := trace.step setXoParity.1 (by omega)
  have same : w 29 = bit (w 28 == w 5) := trace.step setXoParity.2 (by omega)
  have second : field w (five 37) =
      if ((liftRoot (field w (five 0))).val % 2 == 1) == (a.getD 5 0 == 1) then
        liftRoot (field w (five 0))
      else -liftRoot (field w (five 0)) := by
    have keep : w 29 ≠ 0 ↔
        (((liftRoot (field w (five 0))).val % 2 == 1) == (a.getD 5 0 == 1)) = true := by
      have low_bit : w 28 = if (w 23).toNat % 2 = 1 then 1 else 0 := by
        rw [masked]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
        split
        · rename_i h
          rw [h]
          rfl
        · rename_i h
          change _ = 0
          omega
      rw [same, odd, low_bit, parity]
      rcases Nat.mod_two_eq_zero_or_one (w 23).toNat with h | h <;>
        rcases parities with p | p <;> rw [h, p] <;> decide
    have minus : field w (nodes [30, 31, 32, 34, 33]) = -liftRoot (field w (five 0)) := by
      rw [negated, ← y]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
        Int.cast_one, neg_one_mul, add_zero]
    rw [chosen]
    change (if w 29 = 0 then _ else _) = _
    by_cases h : w 29 = 0
    · rw [ite_eq_left h, minus, ite_eq_right (mt keep.mpr (not_not_intro h))]
    · rw [ite_eq_right h, y, ite_eq_left (keep.mp h)]
  have ge : liftRoot (field w (five 0)) ^ 2 = field w (five 0) ^ 3 + 7 →
      ∃ P, liftXWithParity (element (a.take 5) % fieldPrime) (a.getD 5 0 == 1) = some P ∧
        IsGe (Secp.row (geSetXoVar.extract.eval F) 11 a) P.toMathlib := by
    intro is
    have x : (five 0).map (·.of w) = a.take 5 := by
      change [w 0, w 1, w 2, w 3, w 4] = _
      rw [trace.arg 0 (by omega), trace.arg 1 (by omega), trace.arg 2 (by omega),
        trace.arg 3 (by omega), trace.arg 4 (by omega)]
      match a, size with
      | [_, _, _, _, _, _], _ => rfl
    have within : Within ((five 0).map (·.of w)) (magnitude 4) := by
      rw [x]
      have small : Within (a.take 5) (magnitude 1) := List.forall₂_take 5 fit
      exact within_le small (by simp [magnitude])
    have onCurve := (congrArg (fun z : Fp => liftRoot z ^ 2 = z ^ 3 + 7) base).mpr is
    refine liftX_ge low _ ?_ ?_ ?_ onCurve ?_
    · rw [point]
      exact Within.append (Within.append within (bound _ (.tail _ (.head _))))
        (.cons (by decide : (0 : Word).toNat ≤ 2 ^ 32 - 1) .nil)
    · rw [point]
      rfl
    · rw [point, base]
      rfl
    · rw [point, base]
      exact second
  by_cases is : liftRoot (field w (five 0)) ^ 2 = field w (five 0) ^ 3 + 7
  · obtain ⟨P, eq, ge⟩ := ge is
    rw [eq]
    refine ⟨?_, ge⟩
    rw [flag, is_, answer]
    exact ite_eq_left is
  · have off := (congrArg (fun z : Fp => liftRoot z ^ 2 ≠ z ^ 3 + 7) base).mpr is
    rw [liftX_none low _ off]
    change _ = _
    rw [flag, is_, answer]
    exact ite_eq_right is

end BtcLean.Impl.ISA.RV64.CoreSecp
