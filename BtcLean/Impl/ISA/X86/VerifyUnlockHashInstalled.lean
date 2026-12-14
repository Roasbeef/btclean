import BtcLean.Impl.ISA.X86.VerifyUnlockHashPublished

/-!
  # The x86-64 stack contents after HASH160

  Publishing appends the new owned payload after the surviving
  two entries. The temporary's release retains all three.

  Checked claims:
  * The array holds the signature, key and HASH160 of that key in
    occupied slots zero through two, with independent ownership.
  * The caller frame, charge and script suffix remain reusable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- The original two entries and the checked digest item now
occupy three owned slots of the same four-slot array. -/
theorem Released.stack
    (h : Released signature key ptr address array fresh copied released after)
    (transfer : Transferred signature key ptr address array fresh stub copied)
    (base : Dropped signature key ptr address array fresh result returned)
    (reserve : Recycled signature key ptr address array fresh returned request alloc)
    (stack : MainStack permissions live copied.mem sp array 4 [(ptr, signature), (address, key)]) :
    MainStack permissions live after.mem sp array 4
      (hashItems ptr address fresh signature key) := by
  let pair : Items := [(ptr, signature), (address, key)]
  have space : StackCopy.DataAllocation (withRegion (withItems live pair) array 96)
      permissions fresh (Hash160.hash160 key).length := by
    rw [Hash160.hash160_length]
    exact restrictFresh reserve.space fun _ hx => hx.imp_left (mono (fun _ x => .inl x))
  obtain ⟨content, owned, slots⟩ := stack.storage
  have positive : 0 < (Hash160.hash160 key).length := by rw [Hash160.hash160_length]; decide
  obtain ⟨all, storage⟩ := owned.appendWithArray positive slots space
  have low := held (a := sp - 8) (n := 8) (by decide)
  have spill := held (a := sp + 56#64) (n := 8) (by decide)
  have main := held (a := sp + 1984#64 + 8) (n := 8) (by decide)
  refine ⟨by simp [hashItems], by simp [hashItems], h.header stack,
    content.append (ptr := fresh) (bytes := Hash160.hash160 key) (headersOfReads ?_)
      (owned.protectedReads ?_) ?_, all, storage⟩
  · intro i k fit
    have inside : i + k ≤ 96 := fit.trans (by simp)
    have left : DisjointRead (array + 48#64) 24 array 48 := by
      simpa using DisjointRead.atOffsets array (dst := 48) (src := 0)
        (width := 24) (count := 48) (by decide)
    exact h.readAt ((stack.apart low).field i k inside)
      ((stack.apart spill).field i k inside) ((stack.apart main).field i k inside)
      ((left.storeField 8 8 (by decide)).field i k fit)
  · intro a k item away
    exact h.readAt (away _ _ low) (away _ _ spill) (away _ _ main)
      (((slots.apart item).storeField 48 24 (by decide)).storeField 8 8 (by decide))
  rw [Hash160.hash160_length]
  exact h.item transfer base

/-- The spill at +56 stops immediately below the retained
interpreter fields and the array lies outside the frame. -/
theorem Released.retained
    (h : Released signature key ptr address array fresh copied released after)
    (stack : MainStack permissions live copied.mem sp array 4 [(ptr, signature), (address, key)]) :
    Retained copied.mem after.mem := by
  have field {a : Word} {n : Nat} (span : Span live a n) :
      DisjointRead (array + 48#64 + 8) 8 a n :=
    ((stack.apart span).field 48 24 (by decide)).flip.storeField 8 8 (by decide)
  refine ⟨h.readAt ?_ ?_ ?_ (field (held (by decide))), ?_⟩
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  intro off n lo fit _
  have low : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have main : DisjointRead (sp + 1984#64 + 8) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  refine h.readAt ?_ ?_ ?_ (field ?_)
  · simpa using low.field off.toNat n fit
  · apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add]
    omega
  · simpa using main.field off.toNat n fit
  simpa using (held (a := sp) (n := 1856) (by decide)).field off.toNat n fit

/-- The locking bytes following HASH160 are still the original
push and checks at exactly the next cursor. -/
theorem Released.remaining
    (h : Released signature key ptr address array fresh copied released after)
    (ready : Prepared hash signature key ptr address array call copied)
    (size : hash.length = 20) :
    Core.ScriptRange after.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172])) := by
  have low : DisjointRead (sp - 8) 8 (data + 2) 23 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (sp + 56#64) 8 (data + 2) 23 :=
    separate (by decide) (by decide) (by decide)
  have main : DisjointRead (sp + 1984#64 + 8) 8 (data + 2) 23 :=
    separate (by decide) (by decide) (by decide)
  have item : DisjointRead (array + 48#64 + 8) 8 (data + 2) 23 :=
    ((ready.stack.apart (held (by decide))).field 48 24 (by decide)).flip.storeField 8 8
      (by decide)
  apply ready.rest.after
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  have eq := h.readAt (low.field i 1 bound) (spill.field i 1 bound)
    (main.field i 1 bound) (item.field i 1 bound)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
