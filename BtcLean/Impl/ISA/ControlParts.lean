import BtcLean.Impl.ISA.SliceAtMoved
import BtcLean.Impl.ISA.TaprootPath

/-!
  # The parts of a control block in memory

  btcd does not copy the parts of a control block. The internal key and the
  nodes of the path are slices of the witness item. Go moves the start of an
  empty path back to the start of the item if the capacity ends there.

  Checked claims:
  * The slice from byte 1 holds the internal key, and its pointer is not zero.
  * The slice from byte 33 holds the nodes, also without a node.
  * The first byte holds the leaf version and the parity.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot (argument_part)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g c : Word} {depth e top slots n : Nat}
  {I : Word → Prop} {start m : Memory} {control : List UInt8}

private theorem word_nat {k : Nat} (small : k < 2 ^ 64) : (word k).toNat = k :=
  Nat.mod_eq_of_lt small

/-- The first byte of the item. -/
theorem SliceAt.head {P : Word → Prop} (item : SliceAt P start c control)
    (some_ : 0 < control.length) : (control.headD 0).toBitVec = start (readLE start c 8) := by
  have byte := item.byte 0 some_
  rw [show readLE start c 8 + word 0 = _ from BitVec.add_zero _] at byte
  rw [byte, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem some_,
    Option.getD_some]

/-- The internal key is a slice of the item. -/
theorem SliceAt.controlKey (item : SliceAt (fun x => p.readable x ∧ I x) start c control)
    (frame : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : e ≤ depth) (fits : slots ≤ top)
    (size : control.length = 33 + 32 * n) :
    SliceArg p H ⟨sp, e, slots⟩ m (readLE start c 8 + 1) 32 (readLE start (c + 16) 8 + -1)
      ((control.drop 1).take 32) ∧ readLE start c 8 + 1 ≠ 0 := by
  obtain ⟨-, room, span, bytes⟩ := item
  have wrap := span.1
  generalize readLE start c 8 = ptr at *
  generalize readLE start (c + 16) 8 = cap at *
  have long : ((control.drop 1).take 32).length = 32 := by
    rw [List.length_take, List.length_drop]
    omega
  have part := span.field 1 32 (by omega)
  refine ⟨⟨by rw [long]; rfl, ?_, ?_, ?_⟩, fun zero => ?_⟩
  · rw [long, BitVec.toNat_add]
    have one : (-1 : Word).toNat = 2 ^ 64 - 1 := by decide
    omega
  · rw [long]
    exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
      deep fits
  · exact (frame.argument (len := 32) (part.mono fun _ h => h.2)).trans
      (argument_part (l := 32) (by omega) (by omega) bytes)
  have := congrArg BitVec.toNat zero
  rw [BitVec.toNat_add] at this
  change (ptr.toNat + 1) % 2 ^ 64 = 0 at this
  omega

/-- The nodes of the path are a slice of the item. -/
theorem SliceAt.controlNodes (item : SliceAt (fun x => p.readable x ∧ I x) start c control)
    (frame : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : e ≤ depth) (fits : slots ≤ top)
    (size : control.length = 33 + 32 * n) (limit : (readLE start (c + 16) 8).toNat < 2 ^ 63) :
    SliceArg p H ⟨sp, e, slots⟩ m
      (readLE start c 8 + if readLE start (c + 16) 8 = 33 then 0 else 33)
      (word (control.length - 33)) (readLE start (c + 16) 8 + -33) (control.drop 33) := by
  obtain ⟨-, room, span, bytes⟩ := item
  have wrap := span.1
  generalize readLE start c 8 = ptr at *
  generalize readLE start (c + 16) 8 = cap at *
  have room' : (cap + -33).toNat = cap.toNat - 33 := by
    rw [BitVec.toNat_add]
    have all : (-33 : Word).toNat = 2 ^ 64 - 33 := by decide
    omega
  refine ⟨by rw [List.length_drop], by rw [List.length_drop, room']; omega, ?_, ?_⟩
  all_goals by_cases full : cap = 33
  · rw [ite_eq_left full]
    have none_ : (control.drop 33).length = 0 := by
      rw [List.length_drop]
      have : cap.toNat = 33 := by rw [full]; rfl
      omega
    rw [none_]
    have part := span.field 0 0 (by omega)
    exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
      deep fits
  · rw [ite_eq_right full, List.length_drop]
    have part := span.field 33 (control.length - 33) (by omega)
    exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
      deep fits
  · have none_ : control.length - 33 = 0 := by
      have : cap.toNat = 33 := by rw [full]; rfl
      omega
    rw [none_, List.drop_eq_nil_of_le (by omega)]
    rfl
  · rw [ite_eq_right full]
    have part := span.field 33 (control.length - 33) (by omega)
    refine (frame.argument (len := word (control.length - 33)) (by
      rw [word_nat (by omega)]
      exact part.mono fun _ h => h.2)).trans ((argument_part (k := 33)
        (l := control.length - 33) (size := control.length) (by omega) (by omega) bytes).trans
          (List.take_of_length_le (by rw [List.length_drop])))

end BtcLean.Impl.ISA
