import BtcLean.Impl.ISA.X86.VerifyUnlockInputAddress

/-!
  # A SHA call inside the ordinary input loop

  A store to an argument slot or a saved offset may precede the
  call. Those stores are below the receiver and outside the persistent
  locals. The new slice and receiver are both measured at the call.

  Checked claims:
  * A local scalar store and checked CALL produce the writer entry
    with the prior stream and the exact input bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

variable {body : TxBody} {link : Word}

/-- A measured direct Write in the input loop. The index is the one
that will be visible when the callee returns. -/
structure InputPort (s call : State) (j : Nat) (link : Word)
    (bytes data : List UInt8) : Prop where
  /-- The checked caller reaches this very SHA call. -/
  path : CheckedTrace permissions s call
  /-- The site, arguments, scratch, return address and receiver are accessible. -/
  entry : WriterEntry call writerLink link
  /-- The caller's own temporary stores preserve the protected slots. -/
  frame : InputFrame s.mem call.mem
  /-- The earlier receiver still holds the previous input stream. -/
  prior : Core.Sha.Buffered call.mem writerContext bytes
  /-- The two actual argument registers select exactly these bytes. -/
  argument : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = data
  /-- The transaction pointer, loop index, script and SHA receiver are preserved. -/
  regs : call.regs 15 = transaction ∧ call.regs 14 = word j ∧
    call.regs 3 = scriptCode ∧ call.regs 13 = writerContext

/-- A linked input-field call establishes the complete service request
using only its checked memory updates, registers and measured byte slice. -/
theorem InputCursor.prepare (h : InputCursor body i coin hash signature j bytes s)
    (path : CheckedTrace permissions s call)
    (pc : call.pc = coreAMD64Sha256WriteBase) (fs : call.fsBase = s.fsBase)
    (top : call.regs 4 = writerLink) (back : readLE call.mem writerLink 8 = link)
    (canonical : link.toNat < 2 ^ 47)
    (receiver : call.regs 7 = writerContext)
    (regs : call.regs 15 = transaction ∧ call.regs 14 = word n ∧
      call.regs 3 = scriptCode ∧ call.regs 13 = writerContext)
    (frame : InputFrame s.mem call.mem)
    (below : Scan.Framed s.mem call.mem writerLink 632)
    (read : UserSpan permissions.readable (call.regs 6) (call.regs 2).toNat)
    (gap : DisjointRead writerContext 104 (call.regs 6) (call.regs 2).toNat)
    (low : DisjointRead (scratchAt writerLink) 4104 (call.regs 6) (call.regs 2).toNat)
    (arg : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = data) :
    InputPort s call n link bytes data := by
  obtain ⟨code, ex⟩ := h.source.writers.2
  obtain ⟨_, _, _, _, _, tls, df⟩ := h.regs
  have ready := writerEntry (.inl rfl) ⟨pc, Eval.preserve path code ex, ex⟩ top back canonical
    ⟨fs.trans tls, path.direction.trans df⟩ receiver read gap low
  exact ⟨path, ready, frame, h.stream.after below (separate (by decide) (by decide) (by decide)),
    arg, regs⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
