import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.CoreSecp.ScalarArithmetic
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Parse
import BtcLean.Impl.ISA.Secp.Program

/-!
  # Normalization of signatures in Core on RV64

  Core calls the function with the same object for the input and the output.

  Checked claims:
  * The linked function `secp256k1_ecdsa_signature_normalize` replaces the second scalar `s` by
    `Ecdsa.normalizeS s`, keeps the first one, and returns 1 if `s` is above half the group order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1

set_option maxRecDepth 100000

/-- The function `secp256k1_ecdsa_signature_normalize` with one object. -/
def ecdsaSignatureNormalize : Function where
  entry := 0x6b0888
  number := 43
  objects := [{ reg := 11, words := 8, align := 1, read := true, written := true }]
  scalars := []
  same := [(12, 11)]
  sp := 2
  frame := 528
  result := some 10
  kept := saved
  code := ecdsaSignatureNormalizeCode
  pools := [⟨0, 0x9b9b68, [.const 0x5d576e7357a4501d]⟩,
    ⟨0, 0x9b9c40, [.const 0x5d576e7357a4501c]⟩,
    ⟨0, 0x9b9c48, [.const 0xdfe92f46681b20a0]⟩,
    ⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [copy32, scalarNegateSame.toCallee]
  joins := [(7014718, 7014720)]

read_function ecdsaSignatureNormalize 4000

private theorem outs_normalize : ecdsaSignatureNormalize.extract.outs =
    nodes [46, 47, 48, 49, 50, 51, 52, 53] ++ [.node 36] := by decide +kernel

private theorem normalizeOps :
    operationAt ecdsaSignatureNormalize.extract.ops 53 35 =
        some (.binary .left (.node 34) (.const 0x20)) ∧
      operationAt ecdsaSignatureNormalize.extract.ops 53 36 =
        some (.binary .rightSigned (.node 35) (.const 0x20)) ∧
      operationAt ecdsaSignatureNormalize.extract.ops 53 37 =
        some (.binary .equal (.node 36) (.const 0)) := by decide +kernel

set_option exponentiation.threshold 512 in
/-- The function normalizes a signature. -/
theorem ecdsaSignatureNormalize_normalizes {F : Calls} (copies : Copies32 (F 53))
    (negates : NegatesScalar (F 15)) :
    NormalizesSignature (ecdsaSignatureNormalize.extract.eval F) := by
  intro a size reduced
  have trace : Trace F ecdsaSignatureNormalize.extract 53 a
      (wordOf F a ecdsaSignatureNormalize.extract.ops) :=
    Extract.trace (by rw [size]; decide +kernel)
  generalize wordOf F a ecdsaSignatureNormalize.extract.ops = w at trace
  have loaded : (nodes [8, 9, 10, 11]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [0, 1, 2, 3]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [0, 1, 2, 3] ++ [.const 32]) trace (by decide +kernel)
  have loaded' : (nodes [12, 13, 14, 15]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [4, 5, 6, 7]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [4, 5, 6, 7] ++ [.const 32]) trace (by decide +kernel)
  have negated : (nodes [38, 39, 40, 41]).map (·.of w) =
      (List.range' 0 4).map (F 15 ((nodes [12, 13, 14, 15]).map (·.of w))) :=
    call_words trace (by decide +kernel)
  have saved : (nodes [46, 47, 48, 49]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [8, 9, 10, 11]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [8, 9, 10, 11] ++ [.const 32]) trace (by decide +kernel)
  have saved' : (nodes [50, 51, 52, 53]).map (·.of w) =
      (List.range' 0 4).map (F 53 ((nodes [42, 43, 44, 45]).map (·.of w) ++ [32])) :=
    call_words (x := nodes [42, 43, 44, 45] ++ [.const 32]) trace (by decide +kernel)
  have chosen : (nodes [42, 43, 44, 45]).map (·.of w) =
      if w 37 = 0 then (nodes [38, 39, 40, 41]).map (·.of w)
      else (nodes [12, 13, 14, 15]).map (·.of w) :=
    pick_words trace (c := .node 37) (by decide +kernel)
  have copy (x : List Operand) (z : List Operand) (four : x.length = 4)
      (h : z.map (·.of w) = (List.range' 0 4).map (F 53 (x.map (·.of w) ++ [32]))) :
      z.map (·.of w) = x.map (·.of w) := by
    rw [h, ← List.range_eq_range']
    exact copies _ (by rw [List.length_map, four])
  have all : (nodes (List.range 8)).map (·.of w) = a := by
    rw [arguments_words trace (n := 8) (by omega), List.take_of_length_le (by omega)]
  have input : (nodes [8, 9, 10, 11]).map (·.of w) = a.take 4 :=
    (copy _ _ rfl loaded).trans (congrArg (List.take 4) all)
  have input' : (nodes [12, 13, 14, 15]).map (·.of w) = a.drop 4 :=
    (copy _ _ rfl loaded').trans (congrArg (List.drop 4) all)
  have first : (nodes [46, 47, 48, 49]).map (·.of w) = a.take 4 :=
    (copy _ _ rfl saved).trans input
  have second := copy _ _ rfl saved'
  -- the test for a large scalar
  have high : w 34 = if BitVec.ofNat 320 (groupOrder / 2) <
      wide 64 ((nodes [12, 13, 14, 15]).map (·.of w)) then 1 else 0 := by
    simp only [nodes, List.map_cons, List.map_nil, Operand.of, wide, groupOrder, Nat.reduceDiv]
    tape_cone trace [12, 13, 14, 15] [34]
    bv_decide
  have small : limbs 64 ((nodes [12, 13, 14, 15]).map (·.of w)) < 2 ^ 320 := by
    rw [input']
    exact Nat.lt_trans reduced (by decide)
  have flag : w 34 = if groupOrder / 2 < scalar (a.drop 4) then 1 else 0 := by
    rw [high]
    refine if_congr ?_ rfl rfl
    rw [BitVec.lt_def, wide_value small, input', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide)]
  have extended : w 36 = w 34 := by
    have one : w 35 = w 34 <<< 32 := by
      have := trace.step normalizeOps.1 (by omega)
      simpa [Operation.of, Binary.apply, Operand.of] using this
    have two := trace.step normalizeOps.2.1 (by omega)
    simp only [Operation.of, Binary.apply, Operand.of] at two
    rw [two, one, flag]
    split <;> rfl
  have test : w 37 = if w 36 = 0 then 1 else 0 :=
    (trace.step normalizeOps.2.2 (by omega)).trans (equal_apply _ _)
  -- the results
  have results : Secp.row (ecdsaSignatureNormalize.extract.eval F) 8 a =
        (nodes [46, 47, 48, 49]).map (·.of w) ++ (nodes [50, 51, 52, 53]).map (·.of w) ∧
      ecdsaSignatureNormalize.extract.eval F a 8 = w 36 := by
    have result := trace.result
    rw [Extract.result, outs_normalize] at result
    exact ⟨congrArg (List.take 8) result, congrArg (·.getD 8 0) result⟩
  refine ⟨by rw [results.2, extended, flag], ?_, ?_⟩
  · rw [results.1, List.take_left' (by simp [nodes]), first]
  · rw [results.1, List.drop_left' (by simp [nodes]), second, chosen, test, extended, flag,
      Ecdsa.normalizeS]
    by_cases large : groupOrder / 2 < scalar (a.drop 4)
    · rw [ite_eq_left large, ite_eq_left large, ite_eq_right (show ¬(1 : Word) = 0 by decide),
        ite_eq_left (show (0 : Word) = 0 from rfl), negated, ← List.range_eq_range', input']
      refine (negates _ ⟨by rw [List.length_drop]; omega, reduced⟩).trans ?_
      exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right large, ite_eq_right large, ite_eq_left (show (0 : Word) = 0 from rfl),
        ite_eq_right (show ¬(1 : Word) = 0 by decide), input']

end BtcLean.Impl.ISA.RV64.CoreSecp
