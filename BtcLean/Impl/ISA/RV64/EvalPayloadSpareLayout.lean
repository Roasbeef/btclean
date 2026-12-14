import BtcLean.Impl.ISA.RV64.EvalPayloadSpareCopy
import BtcLean.Impl.ISA.RV64.EvalPayloadSparePublish
import BtcLean.Impl.ISA.RV64.EvalPayloadBuffer

/-!
  # RV64 in-place insertion storage

  The runtime protects the existing array in addition to the
  caller's live spans. The unused slot is outside all earlier
  headers, the reader, the caller frame and the stack object.

  Checked claims:
  * The compared end pointers differ for every strictly spare capacity.
  * The next slot is an aligned writable span and earlier headers do not overlap it.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- At the insertion site the caller has a nonempty vector with
room for another element, an empty alternate stack, and a reader
vector containing exactly the payload to append. -/
structure Layout (p : Permissions) (live : Word → Prop) (m : Memory)
    (base : Word) (r : Nat → Word) (array buf : Word) (d count cap : Nat)
    (bytes : List UInt8) : Prop where
  /-- The linked interpreter image is loaded. -/
  image : Text.Mapped base coreRV64EvalScript m
  /-- The interpreter can fetch its instructions. -/
  exec : TextAccess p base coreRV64EvalScript.size
  /-- The runtime protects the interpreter's code. -/
  code : Span live base coreRV64EvalScript.size
  /-- The allocation target is the pinned operator new. -/
  alloc : Text.Mapped (base + 0x20f6be) coreRV64OperatorNew m
  /-- Execution can reach the allocation target. -/
  entry : TextAccess p (base + 0x20f6be) coreRV64OperatorNew.size
  /-- The depth calculation uses the linked reciprocal. -/
  inverse : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m
  /-- The reciprocal load is permitted. -/
  table : DataAccess p.readable (base + 0x2ab478#64) 8
  /-- The reciprocal survives the calls. -/
  constant : Span live (base + 0x2ab478#64) 8
  /-- The caller frame remains live. -/
  frame : Span live (r 2) 1744
  /-- The caller can read its slots. -/
  access : Span p.readable (r 2) 1744
  /-- The stack pointer satisfies the ABI. -/
  aligned : (r 2).toNat % 16 = 0
  /-- Minimal-push policy is disabled. -/
  off : readLE m (r 2 + 112) 8 = 0
  /-- The alternate stack begins at zero. -/
  alt : readLE m (r 2 + 336) 8 = 0
  /-- The alternate stack is empty. -/
  last : readLE m (r 2 + 344) 8 = 0
  /-- The stack vector is live. -/
  stack : Span live (r 9) 24
  /-- The stack vector is readable. -/
  read : Span p.readable (r 9) 24
  /-- The stack vector is writable. -/
  write : Span p.writable (r 9) 24
  /-- Each vector field is naturally aligned. -/
  sa : (r 9).toNat % 8 = 0
  /-- The stack vector lies outside the caller frame. -/
  outside : DisjointRead (r 9) 24 (r 2) 1744
  /-- The vector's three pointers encode the current length and capacity. -/
  stackHeader : Output.Header m (r 9) array (array + word (24 * d)) (array + word (24 * count))
  /-- The entire backing array is independent of the other live data. -/
  block : Heap.Fresh live p.readable p.writable 0 0 array (24 * count)
  /-- At least one item has already been pushed. -/
  nonempty : 0 < d
  /-- All prior pushes passed the stack-size test. -/
  depth : d ≤ 1000
  /-- There is at least one unused slot. -/
  room : d < count
  /-- The reader retains its whole allocation. -/
  source : Span live buf cap
  /-- Updating the stack end cannot modify the reader's data. -/
  separate : DisjointRead (r 9) 24 buf cap
  /-- The copied bytes are readable. -/
  readable : Span p.readable buf bytes.length
  /-- The reader length fits in its allocation. -/
  fits : bytes.length ≤ cap
  /-- The original reader has the specified pointer, length, capacity and bytes. -/
  reader : Output.Holds m (r 2 + 312) buf (buf + word cap) bytes

variable (env : Layout p live m base r array buf d count cap bytes)

include env in
/-- A nonwrapping backing array makes the current end unequal to
the capacity pointer exactly as required by the spare branch. -/
theorem Layout.different :
    array + word (24 * d) ≠ array + word (24 * count) := by
  have small (j : Nat) (bound : j ≤ count) :
      (array + word (24 * j) - array).toNat = 24 * j := by
    rw [BitVec.add_comm array, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    have size := env.block.2.2.2.1
    exact Nat.mod_eq_of_lt (by omega)
  have room := env.room
  intro h
  exact (Nat.ne_of_lt room) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
    ((small d room.le).symm.trans
      ((congrArg (fun x => (x - array).toNat) h).trans (small count le_rfl))))

include env in
/-- The slot at the old end is live across both calls, writable
and aligned. Every earlier vector header lies below it. -/
theorem Layout.unused :
    let here := array + word (24 * d)
    Span (withBuffer live array (24 * count)) here 24 ∧
    Span p.writable here 24 ∧ here.toNat % 8 = 0 ∧ DisjointRead here 24 array (24 * d) := by
  have room := env.room
  have align := env.block.2.2.1
  have size := env.depth
  refine ⟨(bufferLive env.block).field (24 * d) 24 (by omega),
    env.block.2.1.field (24 * d) 24 (by omega), ?_, ?_⟩
  · have div : array.toNat % 8 = 0 := by omega
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    rw [Nat.add_mod, div, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 24) (Nat.dvd_mul_right 24 d))]
  apply DisjointRead.flip
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm array, BitVec.add_sub_cancel,
    word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

include env in
/-- The new slot cannot overlap any original live range. -/
theorem Layout.apart (span : Span live a k) :
    DisjointRead (array + word (24 * d)) 24 a k :=
  (env.block.apart span).storeField (24 * d) 24 (by have := env.room; omega)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
