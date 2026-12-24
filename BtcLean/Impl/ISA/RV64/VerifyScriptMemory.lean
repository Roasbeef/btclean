import BtcLean.Impl.ISA.RV64.VerifyScriptCleanup
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingMemory
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushCaller

/-!
  # The memory read by the signature checks for any script code

  Once the cleanup is over the helper reads its saved registers, both stack
  vectors, the script code and the linked image. The version is a parameter,
  so that the same description serves legacy and witness signatures.

  Checked claims:
  * Writes to the frames below the helper and to the status word keep it.
  * The path through FindAndDelete establishes it with the reference deletion.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script
open VerifyWitness (away sp)
open VerifySequenceFixture (kept)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (StackRoom CheckSaved SignatureStore ScriptImage checkFrame codeObject codeCount
  codeBuffer heldData staticByte deleteScratch SignatureHeader signatureHeader AtDelete ScriptPush
  LoopFrame)
open ScriptDelete (resultBuffer Removed Cleared)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {r : Nat → Word} {m heap : Memory} {version buffer ptr address array base : Word}
  {script code signature key : List UInt8} {n : Nat}

variable [room : StackRoom (BitVec 64)]

/-- What the encoding checks and the checker read. The executed program and
the signed script code are independent of each other. -/
structure ScriptMemory (version : Word) (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The interpreter's limit applies to the locking script. -/
  size : script.length ≤ 10000
  /-- The interpreter's limit applies to the script code. -/
  bound : code.length ≤ 10000
  /-- A long script code is in one of the two buffers. -/
  place : buffer = codeBuffer ∨ buffer = resultBuffer
  /-- The helper's saved registers and its guard are intact. -/
  saved : CheckSaved r m
  /-- The guard cell is intact. -/
  guard : readLE m 0x6028 8 = 0xc0ffee
  /-- The caller passed this signature version. -/
  versioned : readLE m (checkFrame + 20) 4 = version
  /-- The tagged size selects inline or external storage. -/
  count : readLE m (codeObject + 28) 4 = word (codeCount code.length)
  /-- A long script code is reached through the object's pointer. -/
  pointer : 28 < code.length → readLE m codeObject 8 = buffer
  /-- The selected storage contains the complete script code. -/
  bytes : Core.ScriptRange m (heldData buffer code.length)
    (heldData buffer code.length + word code.length) code
  /-- Both stack vectors belong to the caller. -/
  store : SignatureStore m signature key ptr address array
  /-- The linked code and data are intact. -/
  image : ScriptImage script m

/-- The status word and the frames below the helper hold no input. -/
def Spare (base : Word) (n : Nat) : Prop :=
  (0x4000 ≤ base.toNat ∧ base.toNat + n ≤ 0x4004) ∨
    (0x6030 ≤ base.toNat ∧ base.toNat + n ≤ checkFrame.toNat)

omit supplied room in
/-- A single write to spare memory misses the helper's frame and everything above it. -/
theorem Spare.apart (h : Spare base n) {p : Word} {k : Nat} (low : checkFrame.toNat ≤ p.toNat)
    (fit : p.toNat + k < 2 ^ 64) : DisjointRead base n p k := by
  have top : checkFrame.toNat = 0x7570 := rfl
  unfold Spare at h
  exact away (by omega)

/-- Nested calls that write only spare memory keep every input. -/
theorem ScriptMemory.after (h : ScriptMemory version script code signature key buffer ptr address
    array r m) (frame : Framed m heap base n) (spare : Spare base n) :
    ScriptMemory version script code signature key buffer ptr address array r heap := by
  have top : checkFrame.toNat = 0x7570 := rfl
  have store : SignatureStore heap signature key ptr address array :=
    h.store.after (fun i hi => frame _ _ ((spare.apart (by decide) (by decide)
      : DisjointRead base n (sp + 56) 24).field i 8 hi)) fun _ _ _ sep =>
        frame _ _ (sep _ _ (kept (by unfold Spare at spare; omega)))
  have saved : CheckSaved r heap := by
    have old := h.saved
    unfold Framed at frame
    simpa (disch := exact spare.apart (by decide) (by decide)) only [CheckSaved, frame] using old
  have gap : DisjointRead base n (heldData buffer code.length) code.length := by
    have := h.bound
    unfold heldData
    split
    · refine spare.apart (by decide) ?_
      have : codeObject.toNat = 0x75a8 := rfl
      omega
    rcases h.place with eq | eq <;> subst eq
    · have : codeBuffer.toNat = 0x4700000 := rfl
      exact spare.apart (by decide) (by omega)
    have : resultBuffer.toNat = 0x4800000 := rfl
    exact spare.apart (by decide) (by omega)
  refine ⟨h.size, h.bound, h.place, saved, (frame _ _ ?_).trans h.guard,
    (frame _ _ (spare.apart (by decide) (by decide))).trans h.versioned,
    (frame _ _ (spare.apart (by decide) (by decide))).trans h.count,
    fun long => (frame _ _ (spare.apart (by decide) (by decide))).trans (h.pointer long),
    h.bytes.after fun _ hi => frame.byte gap hi, store, h.image.after fun p hp => ?_⟩
  · unfold Spare at spare
    exact away (by
      have : (0x6028 : Word).toNat = 0x6028 := rfl
      omega)
  have one : DisjointRead base n p 1 := by
    unfold Spare at spare
    unfold staticByte at hp
    exact away (by omega)
  simpa [word] using frame.byte one (by decide : 0 < 1)

omit supplied room in
/-- The scan and encoding frames lie below the helper. -/
theorem spareScratch : Spare deleteScratch 336 := .inr (by decide)

omit supplied room in
/-- The caller's status word is spare. -/
theorem spareStatus : Spare 0x4000 4 := .inl (by decide)

/-- The caller's array supplies the two loads of the signature vector. -/
theorem ScriptMemory.header (h : ScriptMemory version script code signature key buffer ptr address
    array r m) : SignatureHeader m array ptr signature.length :=
  signatureHeader h.store

omit supplied in
/-- The three writes of the deletion miss every byte the stack retains. -/
theorem cutStore (reads : ScriptDelete.CutReads m heap)
    (space : KeyHash.BeforeBuffer ptr address array signature key)
    (old : SignatureStore m signature key ptr address array) :
    SignatureStore heap signature key ptr address array := by
  refine old.after (fun i hi => reads _ _ ?_ ?_ ?_) fun a k held sep =>
    reads _ _ (sep _ _ (kept (by decide))) ?_ (sep _ _ (kept (by decide)))
  · exact (away (by decide) : DisjointRead deleteScratch 336 (sp + 56) 24).field i 8 hi
  · exact (away (by decide) : DisjointRead resultBuffer 15000 (sp + 56) 24).field i 8 hi
  · exact (away (by decide) : DisjointRead codeObject 32 (sp + 56) 24).field i 8 hi
  have own : BtcLean.Impl.ISA.Barrier.Private (KeyHash.retained ptr address array signature key)
      resultBuffer 15000 := by
    apply EngineWitness.interval (by decide)
    intro x lo _ taken
    have below := space x taken
    change x.toNat < 0x4600000 at below
    change 0x4800000 ≤ x.toNat at lo
    omega
  exact own.apart (held.mono fun _ h => h.imp_left (Core.StackItems.mono fun _ x => .inl x))

/-- The push, the deletion and the cleanup leave the inputs of the encoding
checks, with the reference deletion as the signed script code. -/
theorem ofDeletion {t b out z u v : State} {data : Word} {ctx : LoopFrame}
    (push : ScriptPush script signature key ptr address array data t b out ctx)
    (space : KeyHash.BeforeBuffer ptr address array signature key)
    (small : signature.length ≤ 520) (size : script.length ≤ 10000)
    (call : AtDelete array out z ctx.flags)
    (removed : Removed script script (pushEncoding signature) z u)
    (cleared : Cleared array ctx.flags u v) :
    ∃ buffer, ScriptMemory 0 script (findAndDelete script (pushEncoding signature)) signature key
      buffer ptr address array t.regs v.mem := by
  obtain ⟨buffer, place, held⟩ := removed.held
  have reads := removed.reads
  rw [call.mem] at reads
  refine ⟨buffer, ?_⟩
  rw [cleared.mem]
  have saved : CheckSaved t.regs u.mem := by
    have old := push.pushed.saved
    unfold ScriptDelete.CutReads at reads
    simpa (disch := exact away (by decide)) only [CheckSaved, reads] using old
  exact ⟨size, held.bound, place, saved,
    (reads _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans (push.guard small),
    held.version, held.count, held.pointer, held.bytes, cutStore reads space push.pushed.store,
    removed.image⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
