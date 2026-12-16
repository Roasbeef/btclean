import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueExit
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureCaller
import BtcLean.Impl.ISA.RV64.VerifyStackTest

/-!
  # The live RV64 verifier stack after a true CHECKSIG

  The return changes only the error word. The result byte is still
  owned by its one live header, independently of the header array.
  The verifier scans those exact bytes.

  Checked claims:
  * The caller owns a single true item and the four-slot allocation.
  * The linked top-item scan takes the success branch with the P2SH selector off.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live kept regs releases readable writable)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (low)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The public caller owns a single true item with exactly one byte
of capacity. Neither that allocation nor its array overlaps live data. -/
theorem TrueOutput.main (h : TrueOutput hash signature key ptr address array v out) :
    Verify.MainStack permissions live out.mem sp array 4 [(payload 2, [1])] := by
  obtain ⟨rfl, z, depth, _, _, _, _, _, _, mem⟩ := h
  obtain ⟨head, slot, byte⟩ := trueStack_header depth.result.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  have data : DisjointRead 0x4000 4 (payload 2) 1 := away (by decide)
  obtain ⟨_, _, _, _, _, alloc, _⟩ := depth.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, space, _⟩ := alloc.1
  have pool : Core.Heap.Fresh live permissions.readable permissions.writable 0 0
      (headers 4) 96 :=
    Eval.Payload.freshPrior depth.result.active.store.contents.2.2 fun _ old => .inl old
  have slots := restrictFresh (more := withItems live []) pool
    (fun _ h => by simpa [withItems] using h)
  have fresh : Core.Heap.Fresh (withRegion (withItems live []) (headers 4) 96)
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
    apply restrictFresh space
    rintro x (hx | hx)
    · have old : live x := by simpa [withItems] using hx
      exact .inl (.inl (.inl old))
    exact .inr hx
  obtain ⟨owned, storage⟩ :=
    Owned.nil.appendWithArray (bytes := [1]) (by decide) slots fresh
  rw [mem, depth.mem]
  refine ⟨by decide, by decide, head.after fun i hi => (frame.field i 8 hi).read_store ..,
    storage, owned, ?_⟩
  intro i hi
  have zero : i = 0 := by simp at hi; omega
  subst i
  refine ⟨slot.after fun i hi => (buffer.field i 8 hi).read_store .., ?_⟩
  intro j hj
  have zero : j = 0 := by change j < 1 at hj; omega
  subst j
  have one := (data.read_store (trueStack v.mem) 0).trans byte
  rw [readByte] at one
  change storeLE 4 (trueStack v.mem) 0x4000 0 (payload 2) = (1 : BitVec 8)
  simpa using congrArg (fun n : Word => n.truncate 8) one

/-- Reading the filled slot takes the true branch. The caller has
the same cleanup frame and saved selector as at the locking call. -/
theorem TrueOutput.test (h : TrueOutput hash signature key ptr address array v out)
    (size : hash.length = 20) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs out.mem ∧
    Verify.EmptyCopy out.mem sp ∧ readLE out.mem (sp + 8) 8 = 0 ∧
    CheckedArrives permissions out
      (Verify.TopChoice coreRV64VerifyScriptBase sp 0x6028 regs out.regs out.mem true) := by
  have view := h.main
  obtain ⟨rfl, z, _, _, pc, ok, ⟨r, caller, restored⟩, image, _⟩ := h
  obtain ⟨env, truth, test, current⟩ := caller.verifier restored image size
    (image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))
  have scan := Verify.MainStack.test (items := []) (ptr := payload 2) (bytes := [1])
    view truth (readable (by decide)) (by decide) current ok (by decide) test
  rw [← pc] at scan
  exact ⟨env, caller.copy, caller.plain, scan⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
