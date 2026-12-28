import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.CoreSecp.FieldNormalize
import BtcLean.Impl.ISA.RV64.CoreSecp.Memcpy
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Link
import BtcLean.Impl.ISA.Secp.Program
import BtcLean.Impl.ISA.Secp.Storage
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # The stored form of a point in Core on RV64

  Checked claims:
  * The linked function `secp256k1_ge_from_storage` reads the two numbers of a stored point into
    limbs.
  * The linked function `secp256k1_pubkey_save` writes the stored form of a point.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp
open BtcLean.Secp256k1 (fieldPrime)

set_option maxRecDepth 100000

/-- The function `secp256k1_ge_from_storage`. -/
def geFromStorage : Function where
  entry := 0x6aa192
  number := 31
  objects := [{ reg := 11, words := 8, read := true, written := false },
    { reg := 10, words := 10, tail := 4, full := true, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 4
  result := none
  kept := saved
  code := geFromStorageCode
  pools := []
  callees := []
  joins := []

read_function geFromStorage 4000

private theorem outs_fromStorage : geFromStorage.extract.outs =
    nodes [27, 28, 24, 29, 32] ++ nodes [30, 31, 33, 34, 35] ++ [.const 0] := by decide +kernel

/-- The function reads a point from its stored form. -/
theorem geFromStorage_reads (F : Calls) : ReadsStorage (geFromStorage.extract.eval F) := by
  refine ReadsStorage.of_check (last := 35) (by decide +kernel) outs_fromStorage rfl rfl
    fun args w trace => ?_
  simp only [nodes, List.map_cons, List.map_nil, Operand.of]
  suffices (_ ∧ _) ∧ (_ ∧ _) from
    ⟨this.1.imp_right Within.of_five, this.2.imp_right Within.of_five⟩
  tape_cone trace [0, 1, 2, 3, 4, 5, 6, 7] [27, 28, 24, 29, 32, 30, 31, 33, 34, 35]
  simp only [wide, Nat.reducePow, Nat.reduceSub]
  bv_decide

/-- The function `secp256k1_pubkey_save`. -/
def pubkeySave : Function where
  entry := 0x6aa2ca
  number := 39
  objects := [{ reg := 11, words := 10, tail := 4, full := true, read := true, written := true },
    { reg := 10, words := 8, align := 1, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 536
  result := none
  kept := saved
  code := pubkeySaveCode
  pools := [⟨0, 0xd04a98, [.addr 35 0]⟩,
    ⟨35, 0, [.addr 36 0]⟩]
  callees := [feImplNormalize.toCallee, feImplNormalizeVar.toCallee, copy64]
  joins := []

read_function pubkeySave 4000

private def saveLinks : List Link :=
  [.call 2 (five 0) 0 (five 11),
    .call 2 (five 5) 0 (five 16),
    .call 51 (nodes [41, 36, 24, 37, 42, 38, 39, 40] ++ [.const 64]) 0
      (nodes [43, 44, 45, 46, 47, 48, 49, 50])]

private theorem outs_save : pubkeySave.extract.outs =
    five 0 ++ five 5 ++ [.node 10] ++ nodes [43, 44, 45, 46, 47, 48, 49, 50] := by decide +kernel

private theorem saveSteps : Extract.programmed pubkeySave.extract
    (magnitude 32 ++ magnitude 32 ++ [2 ^ 64 - 1]) 50 saveLinks [] [] [] = true := by decide +kernel

/-- The function writes the stored form of a point. -/
theorem pubkeySave_writes {F : Calls} (calls : FieldCalls F) (copy : Copies (F 51)) :
    WritesStorage (pubkeySave.extract.eval F) := by
  intro a fit
  obtain ⟨w, trace, steps, -, -⟩ := Extract.program saveSteps calls fit
  have size : a.length = 11 := fit.length_eq
  have eq : a = [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10] := by
    rw [arguments trace, size]
    rfl
  have result := trace.result
  rw [Extract.result, outs_save] at result
  have first := steps _ (.head _)
  have second := steps _ (.tail _ (.head _))
  have copied := steps _ (.tail _ (.tail _ (.head _)))
  simp only [Link.Holds] at first second copied
  have one : Within ((five 0).map (·.of w)) (magnitude 32) := by
    have := List.forall₂_take 5 fit
    rw [eq] at this
    exact this
  have two : Within ((five 5).map (·.of w)) (magnitude 32) := by
    have := List.forall₂_take 5 (List.forall₂_drop 5 fit)
    rw [eq] at this
    exact this
  have normal (x z : List Operand) (within : Within (x.map (·.of w)) (magnitude 32))
      (taken : z.map (·.of w) = (List.range' 0 5).map (F 2 (x.map (·.of w)))) :
      Within (z.map (·.of w)) tight ∧
        element (z.map (·.of w)) = element (x.map (·.of w)) % fieldPrime := by
    have := calls.normal _ within
    rw [Secp.row, List.range_eq_range', ← taken] at this
    exact this
  have x := normal _ _ one first
  have y := normal _ _ two second
  have stored : wide 64 [w 41, w 36, w 24, w 37] = wide 52 ((five 11).map (·.of w)) ∧
      wide 64 [w 42, w 38, w 39, w 40] = wide 52 ((five 16).map (·.of w)) := by
    have xs := Within.five x.1 (by decide)
    have ys := Within.five y.1 (by decide)
    change wide 64 _ = wide 52 [w 11, w 12, w 13, w 14, w 15] ∧
      wide 64 _ = wide 52 [w 16, w 17, w 18, w 19, w 20]
    simp only [Operand.of, Nat.reduceAdd] at xs ys
    tape_cone trace [11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [41, 36, 24, 37, 42, 38, 39, 40]
    simp only [wide, Nat.reducePow, Nat.reduceSub] at xs ys ⊢
    bv_decide
  have data : (nodes [43, 44, 45, 46, 47, 48, 49, 50]).map (·.of w) =
      [w 41, w 36, w 24, w 37, w 42, w 38, w 39, w 40] := by
    rw [copied, ← List.range_eq_range']
    exact copy [w 41, w 36, w 24, w 37, w 42, w 38, w 39, w 40] rfl
  have all : Secp.row (pubkeySave.extract.eval F) 19 a =
      a ++ [w 41, w 36, w 24, w 37, w 42, w 38, w 39, w 40] := by
    rw [← data]
    conv =>
      rhs
      rw [eq]
    exact result
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (List.take 11) all
    rw [List.take_left' size, Secp.row, ← List.map_take, List.take_range] at this
    exact this
  · rw [all, List.drop_left' size]
    refine (stored_value rfl x.1 stored.1).trans (x.2.trans ?_)
    rw [eq]
    rfl
  · rw [all, show 15 = a.length + 4 by rw [size], List.drop_length_add_append]
    refine (stored_value rfl y.1 stored.2).trans (y.2.trans ?_)
    rw [eq]
    rfl

end BtcLean.Impl.ISA.RV64.CoreSecp
