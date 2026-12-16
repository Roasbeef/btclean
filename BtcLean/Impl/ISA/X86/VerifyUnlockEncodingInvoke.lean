import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingInputs

/-!
  # The signature and public-key call frames

  Both calls push a link at the same address. The signature check
  receives the first vector and error pointer. The public-key check
  receives the second vector and the saved base-version address.

  Checked claims:
  * The linked signature call retains all measured inputs.
  * Six pushes install the actual saved registers below the link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- A checked call provides the exact vector pointer, disabled
flags, linked helper address and return word with all saves intact. -/
structure EncodingCall (entryPC returnPC slot : Word) (s t : State) : Prop where
  /-- The call comes from the reached caller. -/
  trace : CheckedTrace permissions s t
  /-- The callee is the designated linked routine. -/
  pc : t.pc = entryPC
  /-- The only write pushes the actual linked continuation. -/
  mem : t.mem = storeLE 8 s.mem (helperSP - 8) returnPC
  /-- RSP points to the link with the same guard base and direction. -/
  frame : t.regs 4 = helperSP - 8 ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- RDI points to the input vector and RSI holds the disabled flags. -/
  args : t.regs 7 = slot ∧ t.regs 6 = 0
  /-- The six saved registers still equal the caller's. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked signature call supplies the signature slot and
status pointer and reaches the linked image. -/
theorem AtEncoding.invoke
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (size : hash.length = 20) :
    ∃ sigEntry, EncodingCall coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array first sigEntry ∧
      sigEntry.regs 2 = registers 9 ∧
      Mapped coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding sigEntry.mem := by
  have src := h.reads.source h.returned.source
  obtain ⟨_, _, _, built⟩ := h.returned.scan.start.1
  have r := built.pushed.returned
  obtain ⟨_, sigEntry, path, pc, tls, mem, top, slot, flags, status, held⟩ :=
    signatureCall (fs := first.fsBase) (f := first.flags) (src.checkSigCode size)
      (executable (by decide) (by decide +kernel)) h.frame.1
      (writable (by decide) (by decide)) ((h.saved 13 (by decide)).trans r.mode.2)
  rw [← h.pc] at path
  have trace : CheckedTrace permissions first sigEntry := path
  exact ⟨sigEntry, ⟨trace, pc, mem, ⟨top, tls.trans h.frame.2.1, trace.direction.trans h.frame.2.2⟩,
    ⟨slot.trans ((h.saved 5 (by decide)).trans r.vectors.1), flags⟩, held⟩,
    status.trans ((h.saved 14 (by decide)).trans r.outputs.1),
    Eval.preserve trace (src.encoding size).1 (executable (by decide) (by decide +kernel))⟩

omit supplied in
/-- The link and six signature-helper saves stay below the caller's
first local word. -/
theorem EncodingCall.savedFrame
    (call : EncodingCall target link array s t) :
    Scan.Framed s.mem (Eval.CheckSig.prologue t.mem findSP t.regs) findSP 192 := by
  intro a n gap
  have save : DisjointRead findSP 184 a n := fun i hi => le_trans (by decide) (gap i hi)
  rw [Eval.CheckSig.saveFrame _ _ _ _ _ save, call.mem]
  exact (gap.storeField 184 8 (by decide)).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
