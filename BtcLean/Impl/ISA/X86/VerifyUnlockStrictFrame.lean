import BtcLean.Impl.ISA.X86.VerifyUnlockShortPair
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictFill
import BtcLean.Impl.ISA.Core.SecpStrictReadback

/-!
  # The live parser frame at a strict width decision

  The response may have written the signature object. The compact
  input, saved words and public key must still refer to the same
  verifier invocation.

  Checked claims:
  * Writes to the compact input and link preserve the live frame.
    Strict framing comes from the original signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- The compact pointers and public key are live while the parser
chooses a data call, a reset or the final checked return. -/
structure StrictFrame (b e t : State) : Prop where
  /-- R12 still names the signature result and R13 names the compact input. -/
  ptr : t.regs 12 = verifySP + 64 ∧ t.regs 13 = derSP
  /-- R14 and R15 retain the DER caller's incoming values. -/
  kept : t.regs 14 = e.regs 14 ∧ t.regs 15 = e.regs 15
  /-- The thread base and direction flag match the parser ABI. -/
  thread : t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- The stack canary, four registers and return link are intact. -/
  saved : DerSaved e t.mem
  /-- All 64 public key bytes remain those supplied by SEC1 parsing. -/
  key : ShaReply.argument t.mem verifySP 64 = ShaReply.argument b.mem verifySP 64
  /-- The writes remain inside the established verifier footprint. -/
  frame : Scan.Framed e.mem t.mem 0x27000 984

/-- The stores to the local input and the nested return link preserve
the parser's saved frame and verifier key for the next call. -/
theorem StrictFrame.advance (h : StrictFrame b e t) (path : CheckedTrace permissions t s)
    (low : Scan.Framed t.mem s.mem 0x27000 784)
    (output : s.regs 12 = t.regs 12) (input : s.regs 13 = t.regs 13)
    (a : s.regs 14 = t.regs 14) (d : s.regs 15 = t.regs 15)
    (fs : s.fsBase = t.fsBase) : StrictFrame b e s := by
  refine ⟨⟨output.trans h.ptr.1, input.trans h.ptr.2⟩, ⟨a.trans h.kept.1, d.trans h.kept.2⟩,
    ⟨fs.trans h.thread.1, path.direction.trans h.thread.2⟩, h.saved.afterClear low,
    (belowKey low (by decide)).trans h.key, ?_⟩
  exact fun p n gap =>
    (low p n (fun j hj => (by decide : 784 ≤ 984).trans (gap j hj))).trans (h.frame p n gap)

/-- Both strict INTEGER records are read from the same shortened
signature after the initialization response. -/
theorem AtDerEntry.strictFields (entry : AtDerEntry signature y b e)
    (pair : StrictFields signature.dropLast left right x z)
    (frame : Scan.Framed e.mem m 0x27000 984) :
    ShortInput m (payload 4) left right x z := by
  have input := entry.data.2
  rw [entry.args.2.1] at input
  have gap : DisjointRead 0x27000 984 (payload 4) 130 :=
    separate (by decide) (by decide) (by decide)
  have fit := pair.fit
  have len := pair.length
  apply FieldAt.strict _ pair
  exact fun j hj => (frame.byte gap (i := j) (by omega)).trans (input j hj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
