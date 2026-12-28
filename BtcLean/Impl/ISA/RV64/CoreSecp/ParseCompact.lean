import BtcLean.Impl.ISA.RV64.CoreSecp.Bytes
import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.Secp.Program

/-!
  # The parser for compact signatures in Core on RV64

  Checked claims:
  * The linked function `secp256k1_ecdsa_signature_parse_compact` returns 1 and writes the two
    scalars if both numbers are below the group order. Otherwise it returns 0 and writes zero
    bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1

set_option maxRecDepth 100000

/-- The function `secp256k1_ecdsa_signature_parse_compact`. -/
def ecdsaSignatureParseCompact : Function where
  entry := 0x6b0558
  number := 42
  objects := [{ reg := 11, words := 8, align := 1, read := false, written := true },
    { reg := 12, words := 8, align := 1, read := true, written := false }]
  scalars := []
  sp := 2
  frame := 530
  result := some 10
  kept := saved
  code := ecdsaSignatureParseCompactCode
  pools := [⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [scalarSetB32Flag.toCallee, copy32, fill64]
  joins := [(7013802, 7013840)]

read_function ecdsaSignatureParseCompact 4000

private theorem outs_compact : ecdsaSignatureParseCompact.extract.outs =
    nodes [41, 42, 43, 44, 45, 46, 47, 48] ++ [.node 40] := by decide +kernel

private theorem compactOps :
    operationAt ecdsaSignatureParseCompact.extract.ops 48 13 =
        some (.binary .left (.node 12) (.const 0x20)) ∧
      operationAt ecdsaSignatureParseCompact.extract.ops 48 14 =
        some (.binary .rightSigned (.node 13) (.const 0x20)) ∧
      operationAt ecdsaSignatureParseCompact.extract.ops 48 20 =
        some (.binary .left (.node 19) (.const 0x20)) ∧
      operationAt ecdsaSignatureParseCompact.extract.ops 48 21 =
        some (.binary .rightSigned (.node 20) (.const 0x20)) ∧
      operationAt ecdsaSignatureParseCompact.extract.ops 48 22 =
        some (.binary .or (.node 14) (.node 21)) ∧
      operationAt ecdsaSignatureParseCompact.extract.ops 48 23 =
        some (.binary .equal (.node 22) (.const 0)) := by decide +kernel

/-- The function parses a signature from two numbers with 32 bytes. -/
theorem ecdsaSignatureParseCompact_parses {F : Calls} (reads : ReadsScalarFlag (F 116))
    (copies : Copies32 (F 53)) (fills : Fills (F 52)) :
    ParsesCompact (ecdsaSignatureParseCompact.extract.eval F) := by
  intro a size
  have trace : Trace F ecdsaSignatureParseCompact.extract 48 a
      (wordOf F a ecdsaSignatureParseCompact.extract.ops) :=
    Extract.trace (by rw [size]; decide +kernel)
  generalize wordOf F a ecdsaSignatureParseCompact.extract.ops = w at trace
  have first : (nodes [8, 9, 10, 11, 12]).map (·.of w) =
      (List.range' 0 5).map (F 116 ((nodes [0, 1, 2, 3]).map (·.of w))) :=
    call_words trace (by decide +kernel)
  have second : (nodes [15, 16, 17, 18, 19]).map (·.of w) =
      (List.range' 0 5).map (F 116 ((nodes [4, 5, 6, 7]).map (·.of w))) :=
    call_words trace (by decide +kernel)
  have zeroed : (nodes [24, 25, 26, 27, 28, 29, 30, 31]).map (·.of w) =
      (List.range' 0 8).map (F 52 [0, 64]) :=
    call_words (x := [.const 0, .const 64]) trace (by decide +kernel)
  have copied : (nodes [32, 33, 34, 35]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [8, 9, 10, 11]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [8, 9, 10, 11] ++ [.const 32]) trace (by decide +kernel)
  have copied' : (nodes [36, 37, 38, 39]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [15, 16, 17, 18]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [15, 16, 17, 18] ++ [.const 32]) trace (by decide +kernel)
  have code : [w 40] = if w 23 = 0 then [0] else [1] :=
    pick_words trace (c := .node 23) (x := [.const 1]) (y := [.const 0]) (z := [.node 40])
      (by decide +kernel)
  have data : (nodes [41, 42, 43, 44, 45, 46, 47, 48]).map (·.of w) =
      if w 23 = 0 then (nodes [24, 25, 26, 27, 28, 29, 30, 31]).map (·.of w)
      else (nodes [32, 33, 34, 35, 36, 37, 38, 39]).map (·.of w) :=
    pick_words trace (c := .node 23) (by decide +kernel)
  have input : (nodes [0, 1, 2, 3]).map (·.of w) = a.take 4 :=
    arguments_words trace (n := 4) (by omega)
  have input' : (nodes [4, 5, 6, 7]).map (·.of w) = a.drop 4 := by
    have all : (nodes (List.range 8)).map (·.of w) = a := by
      rw [arguments_words trace (n := 8) (by omega), List.take_of_length_le (by omega)]
    exact congrArg (List.drop 4) all
  rw [input] at first
  rw [input'] at second
  -- the two scalars and their flags
  obtain ⟨value, flag⟩ := reads (a.take 4) (by rw [List.length_take]; omega)
  obtain ⟨value', flag'⟩ := reads (a.drop 4) (by rw [List.length_drop]; omega)
  have scalars : (nodes [8, 9, 10, 11]).map (·.of w) = Secp.row (F 116) 4 (a.take 4) :=
    (congrArg (List.take 4) first).trans (by rw [Secp.row, List.range_eq_range']; rfl)
  have scalars' : (nodes [15, 16, 17, 18]).map (·.of w) = Secp.row (F 116) 4 (a.drop 4) :=
    (congrArg (List.take 4) second).trans (by rw [Secp.row, List.range_eq_range']; rfl)
  have over : w 12 = if bigEndian (a.take 4) < groupOrder then 0 else 1 :=
    (congrArg (·.getD 4 0) first).trans flag
  have over' : w 19 = if bigEndian (a.drop 4) < groupOrder then 0 else 1 :=
    (congrArg (·.getD 4 0) second).trans flag'
  have copy : (nodes [32, 33, 34, 35]).map (·.of w) = Secp.row (F 116) 4 (a.take 4) := by
    rw [copied, ← List.range_eq_range', ← scalars]
    exact copies _ rfl
  have copy' : (nodes [36, 37, 38, 39]).map (·.of w) = Secp.row (F 116) 4 (a.drop 4) := by
    rw [copied', ← List.range_eq_range', ← scalars']
    exact copies _ rfl
  have zeros : (nodes [24, 25, 26, 27, 28, 29, 30, 31]).map (·.of w) = List.replicate 8 0 := by
    rw [zeroed]
    change [F 52 [0, 64] 0, F 52 [0, 64] 1, F 52 [0, 64] 2, F 52 [0, 64] 3, F 52 [0, 64] 4,
      F 52 [0, 64] 5, F 52 [0, 64] 6, F 52 [0, 64] 7] = _
    rw [fills 0 (by decide), fills 1 (by decide), fills 2 (by decide), fills 3 (by decide),
      fills 4 (by decide), fills 5 (by decide), fills 6 (by decide), fills 7 (by decide)]
    rfl
  -- the test of the flags
  have value_ {i : Nat} {op : Operation}
      (h : operationAt ecdsaSignatureParseCompact.extract.ops 48 i = some op) (le : i ≤ 48) :
      w i = op.of F w := trace.step h le
  have shifted {i j : Nat}
      (one : operationAt ecdsaSignatureParseCompact.extract.ops 48 i =
        some (.binary .left (.node j) (.const 0x20))) (le : i ≤ 48)
      (two : operationAt ecdsaSignatureParseCompact.extract.ops 48 (i + 1) =
        some (.binary .rightSigned (.node i) (.const 0x20))) (le' : i + 1 ≤ 48)
      (small : w j = 0 ∨ w j = 1) : w (i + 1) = w j := by
    have first := value_ one le
    have second := value_ two le'
    simp only [Operation.of, Binary.apply, Operand.of] at first second
    rw [second, first]
    rcases small with h | h <;> rw [h] <;> rfl
  have extended : w 14 = w 12 :=
    shifted compactOps.1 (by omega) compactOps.2.1 (by omega)
      (by rw [over]; split <;> simp)
  have extended' : w 21 = w 19 :=
    shifted compactOps.2.2.1 (by omega) compactOps.2.2.2.1 (by omega)
      (by rw [over']; split <;> simp)
  have joined : w 22 = w 12 ||| w 19 := by
    have := value_ compactOps.2.2.2.2.1 (by omega)
    simp only [Operation.of, Binary.apply, Operand.of] at this
    rw [this, extended, extended']
  have test : w 23 = if w 22 = 0 then 1 else 0 :=
    (value_ compactOps.2.2.2.2.2 (by omega)).trans (equal_apply _ _)
  -- the results
  have results : Secp.row (ecdsaSignatureParseCompact.extract.eval F) 8 a =
        (nodes [41, 42, 43, 44, 45, 46, 47, 48]).map (·.of w) ∧
      ecdsaSignatureParseCompact.extract.eval F a 8 = w 40 := by
    have result := trace.result
    rw [Extract.result, outs_compact] at result
    exact ⟨congrArg (List.take 8) result, congrArg (·.getD 8 0) result⟩
  rw [results.1, results.2]
  by_cases small : bigEndian (a.take 4) < groupOrder ∧ bigEndian (a.drop 4) < groupOrder
  · rw [ite_eq_left small]
    have none_ : w 23 = 1 := by
      rw [test, joined, over, over', ite_eq_left small.1, ite_eq_left small.2]
      rfl
    have copies_ : (nodes [41, 42, 43, 44, 45, 46, 47, 48]).map (·.of w) =
        Secp.row (F 116) 4 (a.take 4) ++ Secp.row (F 116) 4 (a.drop 4) := by
      rw [data, none_, ite_eq_right (by decide), ← copy, ← copy']
      rfl
    have one : w 40 = 1 := by
      rw [none_, ite_eq_right (by decide)] at code
      exact List.head_eq_of_cons_eq code
    refine ⟨one, ?_, ?_⟩
    · rw [copies_, List.take_left' (by simp [Secp.row]), value,
        Nat.mod_eq_of_lt small.1]
    · rw [copies_, List.drop_left' (by simp [Secp.row]), value',
        Nat.mod_eq_of_lt small.2]
  · rw [ite_eq_right small]
    have large : w 23 = 0 := by
      rw [test, joined, over, over']
      by_cases one : bigEndian (a.take 4) < groupOrder <;>
        by_cases two : bigEndian (a.drop 4) < groupOrder
      · exact absurd ⟨one, two⟩ small
      all_goals
        simp only [one, two, ite_true, ite_false]
        rfl
    refine ⟨?_, ?_⟩
    · rw [large, ite_eq_left rfl] at code
      exact List.head_eq_of_cons_eq code
    · rw [data, large, ite_eq_left rfl, zeros]

end BtcLean.Impl.ISA.RV64.CoreSecp
