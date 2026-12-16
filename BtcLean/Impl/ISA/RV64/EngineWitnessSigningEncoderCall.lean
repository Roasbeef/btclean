import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeEntry

/-!
  # The measured RV64 transaction encoder invocation

  Checked claims:
  * The captured transaction and writer reach the base-encoding call.
  * The input pointer, four-byte method and prior links survive the prologue.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The callback reserves 64 bytes below the driver's stack. -/
def encoderSP : Word := driverSP - 64

/-- The linked serializer is called with the measured transaction
pointer, writer and protocol arguments. Its caller saves the tag and
both writer words in the argument area. -/
structure EncoderCall (method : UInt8) (f g : State) : Prop where
  /-- The call starts at the previous callback entry. -/
  trace : CheckedTrace permissions f g
  /-- The callee is the linked transaction encoder. -/
  pc : g.pc = btcdRV64TxEncodeBase
  /-- The link points just after the encoder call. -/
  link : g.regs 1 = btcdRV64CalcSignatureHashFuncBase + 60
  /-- The transaction receiver is the working transaction. -/
  body : g.regs 10 = signingSP + 72
  /-- The interface arguments are the fresh table and the original digest. -/
  writer : g.regs 11 = writerPtr ∧ g.regs 12 = hashPtr
  /-- Protocol version zero and base encoding are passed. -/
  mode : g.regs 13 = 0 ∧ g.regs 14 = 1
  /-- The current stack and goroutine identify the callback. -/
  caller : g.regs 2 = encoderSP ∧ g.regs 27 = 0x6000
  /-- Changes stay within the callback and its argument words. -/
  frame : Framed f.mem g.mem encoderSP 88
  /-- The link from the indirect caller occupies the first slot. -/
  ret : readLE g.mem encoderSP 8 = btcdRV64DoubleHashRawBase + 176
  /-- The low four bytes of the full signing method are saved. -/
  tag : (readLE g.mem (encoderSP + 56) 4).truncate 32 = method.toUInt32.toBitVec
  /-- The immediately preceding frame retains its incoming link. -/
  saved : readLE g.mem driverSP 8 = btcdRV64CalcSignatureHashBase + 502
  /-- Both writer words are recovered from the caller's argument area. -/
  spills : readLE g.mem (encoderSP + 72) 8 = writerPtr ∧
    readLE g.mem (encoderSP + 80) 8 = hashPtr

/-- The preserved driver guard lets the actual callback enter its linked
transaction encoder without taking the stack-growth branch. -/
theorem CallbackAt.invoke (start : CallbackAt tx i h sig method ptr e f)
    (state : TableState x e) : ∃ g, EncoderCall method f g := by
  have images : SigningSerial f.mem := start.call.mem.symm ▸ state.linked
  have code := SigningSerial.callback images
  have top : f.regs 2 = encoderSP + 64 := start.call.caller.1.trans (by decide)
  have guard : (readLE f.mem (f.regs 27 + 16) 8).toNat < (f.regs 2).toNat := by
    rw [start.call.mem, start.call.caller.1, start.call.caller.2, state.guard]
    decide
  obtain ⟨g, run, pc, link, receiver, table, obj, protocol, mode, sp, gor, frame,
      ret, tag, saved, tab, digest⟩ :=
    enterEncoder code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [start.call.caller.2]; exact ⟨by decide, readable (by decide)⟩) guard
      (by rw [start.call.closure]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [start.call.closure]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [start.call.closure]; exact separate (by decide) (by decide) (by decide))
      (by rw [start.call.closure]; exact separate (by decide) (by decide) (by decide))
  rw [← start.call.pc] at run
  rw [show encoderSP + 64 = driverSP by decide, start.call.mem, state.saved.1] at saved
  exact ⟨g, run, pc, link, receiver.trans start.address,
    ⟨table.trans start.call.args.1, obj.trans start.call.args.2⟩,
    ⟨protocol, mode⟩, ⟨sp, gor.trans start.call.caller.2⟩, frame, ret.trans start.call.link,
    tag.trans start.tag, saved, tab.trans start.call.args.1, digest.trans start.call.args.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
