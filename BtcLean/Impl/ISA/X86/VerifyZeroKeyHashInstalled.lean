import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashPublished
import BtcLean.Impl.ISA.X86.VerifyUnlockHashInstalled

/-!
  # OP_HASH160 publication with an empty key, installed

  The second occupied slot holds a null vector throughout this
  operation.

  Checked claims:
  * The signature, null key and digest have valid storage and retained
    control.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied released after ended : State}
  {r : Nat → Word}

/-- The original two entries and the checked digest item now occupy three
slots, with a null key between the signature and the digest, of the same
four-slot array. -/
theorem installedZeroKey
    (h : Released signature [] (signatureSlot signature) 0 array fresh copied released after)
    (transfer : Transferred signature [] (signatureSlot signature) 0 array fresh stub copied)
    (base : ZeroKeyDropped signature array fresh result returned)
    (reserve : Recycled signature [] (signatureSlot signature) 0 array fresh returned request alloc)
    (stack : ItemStack permissions live copied.mem sp array 4 (zeroKeyItems signature)) :
    ItemStack permissions live after.mem sp array 4
      (hashItems (signatureSlot signature) 0 fresh signature []) := by
  let pair : Items := (zeroKeyItems signature)
  have space : StackCopy.DataAllocation (withRegion (withItems live pair) array 96)
      permissions fresh (Hash160.hash160 []).length := by
    rw [Hash160.hash160_length]
    exact restrictFresh reserve.space fun _ hx => hx.imp_left (mono (fun _ x => .inl x))
  obtain ⟨content, owned, slots⟩ := stack.storage
  have positive : 0 < (Hash160.hash160 []).length := by rw [Hash160.hash160_length]; decide
  obtain ⟨all, storage⟩ := owned.appendWithArray positive slots space
  have low := held (a := sp - 8) (n := 8) (by decide)
  have spill := held (a := sp + 56#64) (n := 8) (by decide)
  have main := held (a := sp + 1984#64 + 8) (n := 8) (by decide)
  refine ⟨by simp [hashItems], by simp [hashItems], releaseZeroKeyHeader h stack,
    content.append (ptr := fresh) (bytes := Hash160.hash160 []) (headersOfReads ?_)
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
  exact h.itemAt transfer base.slots base.dup

/-- The spill at +56 stops immediately below the retained
interpreter fields and the array lies outside the frame. -/
theorem retainedZeroKey
    (h : Released signature [] (signatureSlot signature) 0 array fresh copied released after)
    (stack : ItemStack permissions live copied.mem sp array 4 (zeroKeyItems signature)) :
    KeyHash.Retained copied.mem after.mem := by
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
theorem remainingZeroKey
    (h : Released signature [] (signatureSlot signature) 0 array fresh copied released after)
    (ready : ZeroKeyPrepared hash signature array call copied)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
