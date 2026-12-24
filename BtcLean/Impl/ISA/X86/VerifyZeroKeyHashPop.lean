import BtcLean.Impl.ISA.X86.VerifyZeroKeyDigest
import BtcLean.Impl.ISA.X86.EvalHashPopEmpty
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRemoved

/-!
  # Removing the empty OP_DUP copy after HASH160 on x86-64

  The jump from the hash finalizer reaches the ordinary pop. Its
  third header is null, so the handler shortens the vector and
  goes on to the capacity test without a sized delete.

  Checked claims:
  * No library call separates the finalizer from the digest request.
  * Reads outside the main vector end field are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open StackItems (Items withItems withRegion Contents Backed restrictFresh headersOfReads)
open Eval.Payload.Initial (zeroKeyItems)
open Eval.Hash (popNull nullPopCode_eq rejoin rejoinCode_eq)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {signature hash : List UInt8} {a array fresh : Word} {n : Nat}
  {s call result returned : State}

/-- The signature has an occupied first slot only when it has bytes. -/
abbrev signatureSlot (signature : List UInt8) : Word :=
  if signature = [] then 0 else Core.SequencePool.payload 0

/-- The checked pop retains the signature and the original empty key. -/
structure ZeroKeyDropped (signature : List UInt8) (array fresh : Word)
    (result returned : State) : Prop where
  /-- The surviving payload is below the digest's pool slot. -/
  earlier : Core.SequencePool.Earlier live (zeroKeyItems signature)
  /-- The duplicated entry sits in the third of four slots. -/
  slots : array = Core.SequencePool.headers 4
  /-- Payload index two remains reserved for the digest. -/
  dup : fresh = Core.SequencePool.payload 2
  /-- The finalizer return leads directly to the capacity test. -/
  path : CheckedTrace permissions result returned
  /-- The null branch lands after the sized-delete continuation. -/
  pc : returned.pc = coreAMD64EvalScriptBase + 2903
  /-- The frame, script and retired slot are available to the next request. -/
  saved : returned.regs 4 = sp ∧ returned.regs 5 = sp + 1840 ∧
    returned.regs 12 = result.regs 12 ∧
    returned.regs 3 = array + 48#64 ∧
    returned.fsBase = 0x6000 ∧ returned.directionFlag = false
  /-- Only the occupied end is changed. -/
  mem : returned.mem = storeLE 8 result.mem (sp + 1984#64 + 8)
    (array + 48#64)
  /-- The interpreter image is intact. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript returned.mem
  /-- The linked operator new is intact. -/
  alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew returned.mem
  /-- The later sized delete of the digest vector is intact. -/
  free : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete returned.mem
  /-- The counter still reserves payload index two. -/
  supply : Supply returned.mem 3

/-- The finalized digest and three-item stack determine the null pop. -/
theorem ZeroKeyDigested.drop (h : ZeroKeyDigested flags hash signature s call result) :
    ∃ returned, ZeroKeyDropped signature (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) result returned := by
  have value := h.value
  have code := region_mapped value.code 9658 5
  have exec := region_span value.exec (by decide +kernel : 9658 + 5 ≤ coreAMD64EvalScript.size)
  rw [← rejoinCode_eq] at code exec
  have jump := rejoin (r := result.regs) (f := result.flags) (fs := result.fsBase)
    code exec (by decide)
  rw [← show result.pc = coreAMD64EvalScriptBase + 9658#64 + 0 from value.pc] at jump
  obtain ⟨_, u, trace, pc, fs, regs, mem⟩ := jump
  have image := region_mapped value.code 2843 44
  have ex := region_span value.exec (by decide +kernel : 2843 + 44 ≤ coreAMD64EvalScript.size)
  rw [← nullPopCode_eq] at image ex
  have arg : readLE result.mem (sp + 160#64) 8 = sp + 1984#64 :=
    h.control.2.2.2.2.2.2.1.trans h.control.1
  have run := popNull (r := result.regs) (f := u.flags) (fs := u.fsBase)
    image ex value.top.2.1 arg value.stack.header
    (value.stack.storage.1 2 (show 2 < 3 by decide)).1.1 (readable (by decide))
    (readable (by decide)) (writable (by decide) (by decide)) (readable (by decide)) (by decide)
  rw [← show u.pc = coreAMD64EvalScriptBase + 2843#64 + 0 from pc, ← regs, ← mem] at run
  obtain ⟨_, t, path, target, tls, top, bp, script, _, slot, df, writes⟩ := run
  have full := trace.trans path
  have images := h.images.path full
  refine ⟨t, h.earlier, rfl, rfl, full, target, ⟨?_, bp, by rw [script, regs], slot,
    tls.trans (fs.trans value.top.2.2), ?_⟩, by rw [mem] at writes; exact writes,
    images.code, images.alloc, images.free, value.supply.path full⟩
  · rw [top, regs]
    exact value.top.1
  unfold State.directionFlag dfSlot
  rw [df, regs]
  exact value.saved.2.2

/-- Reads outside the occupied end are unchanged. -/
theorem ZeroKeyDropped.readAt (h : ZeroKeyDropped signature array fresh result returned)
    (main : DisjointRead (sp + 1992#64) 8 a n) :
    readLE returned.mem a n = readLE result.mem a n := by
  rw [h.mem]
  exact main.read_store ..

/-- The loop and guard fields are outside the vector header. -/
theorem ZeroKeyDropped.retained (h : ZeroKeyDropped signature array fresh result returned) :
    KeyHash.Retained result.mem returned.mem := by
  refine ⟨h.readAt (separate (by decide) (by decide) (by decide)), ?_⟩
  intro off n _ fit _
  have gap : DisjointRead (sp + 1992#64) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  exact h.readAt (by simpa using gap.field off.toNat n fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
