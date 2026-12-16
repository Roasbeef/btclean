import BtcLean.Impl.ISA.X86.VerifyUnlockModeStart
import BtcLean.Impl.ISA.X86.VerifyUnlockInputWrite

/-!
  # Checked writes from a regular input cursor

  Checked claims:
  * The existing writer receives the measured slice and saved link.
  * Every permitted response extends the current prefix and preserves
    the selected mode, original input index and effective count.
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

variable {method : UInt8} {body : TxBody} {link : Word}

/-- The entered writer is backed by the original mapping, reached registers
and the exact bytes read from the request. -/
theorem ModeCursor.prepare
    (h : ModeCursor method body i coin hash signature j bytes s)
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

/-- Every independent scratch choice gives a write receipt and each such
receipt carries the same current input and updated stream. -/
theorem ModeCursor.respond
    (h : ModeCursor method body i coin hash signature j bytes s)
    (port : InputPort s call n link bytes data) (fits : bytes.length + data.length < 2 ^ 64)
    (scratch : Memory) :
    (∃ out, writerReply scratch call = some out) ∧
    ∀ out, writerReply scratch call = some out →
      WriterReceipt bytes data writerLink link scratch call out ∧
      ModeCursor method body i coin hash signature n (bytes ++ data) out := by
  obtain ⟨out, receipt⟩ := port.entry.extend port.prior port.argument fits scratch
  refine ⟨⟨out, receipt.reply⟩, ?_⟩
  intro other accepted
  obtain rfl := Option.some.inj (accepted.symm.trans receipt.reply)
  obtain ⟨a, b, c, d⟩ := port.regs
  obtain ⟨rbx, _, _, r13, r14, r15⟩ := receipt.kept
  exact ⟨receipt, h.after (port.frame.trans receipt.inputFrame)
    ⟨receipt.result.1, r15.trans a, r14.trans b, rbx.trans c, r13.trans d, receipt.thread⟩
    receipt.data⟩

/-- Each scratch choice gives a writer trace to the next actual local
continuation and preserves the measured prefix in that same state. -/
theorem ModeCursor.write
    (h : ModeCursor method body i coin hash signature j bytes s)
    (port : InputPort s call n link bytes data) (fits : bytes.length + data.length < 2 ^ 64)
    (scratch : Memory) :
    ∃ out, InputWrite s out n link bytes data scratch ∧
      ModeCursor method body i coin hash signature n (bytes ++ data) out := by
  obtain ⟨⟨out, got⟩, all⟩ := h.respond port fits scratch
  obtain ⟨receipt, live⟩ := all out got
  exact ⟨out, ⟨call, port, receipt⟩, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
