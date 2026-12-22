import BtcLean.Impl.ISA.X86.VerifyNullAtCommitment
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralSource

/-!
  # Identifying the loaded P2PKH literal

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * Publication preserves the initial interpreter's external reads and literal frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {m scratch : Memory} {back call done ripemd fin result ended : State}
  {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- The locking read, both handlers, the hash responses and
publication preserve every external read from the original caller. -/
theorem NullPublished.external (published : NullPublished flags hash key s
      call result ended)
    (h : NullAtHash flags m sig hash key s t u v)
    (writer : NullWriter hash key v back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (a : Word) (n : Nat) (safe : External a n) : readLE ended.mem a n = readLE m a n := by
  have effects := writer.frame.extend (ripemd := ripemd) (result := result)
    sha.effects ripe.effects
  have writes := h.2.1.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have frame := safe.1.2.2.1
  rw [published.toNullHashComplete.external safe,
    effects _ _ safe.2 (frame.storeField 960 784 (by decide))
      (bufferAway (digestSpaceOnly h.space) safe.1.1),
    writes.externalRead (Eval.Numeric.childGap h.1.lock.inputs.copy.depth safe.1.2.1)
      (stackPrefix frame (by decide)), h.1.reads _ _ safe.1]
  exact h.1.lock.frame.1 _ _ safe.1

private theorem minimalClear (flags : Script.Flags) : Spend.coreFlagWord flags &&& 64 = 0 := by
  have clear := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.2
  have mask : (~~~(0x20e15 : BitVec 32) &&& 64) = 64 := by decide
  calc
    _ = Spend.coreFlagWord flags &&& (~~~(0x20e15 : BitVec 32) &&& 64) := by rw [mask]
    _ = 0 := by rw [← BitVec.and_assoc, clear]; decide

/-- The two charged operations leave the original locking interpreter
at the 20-byte push with its checked policy and caller frame. -/
theorem NullPublished.literalFrame [supplied : Core.CallerMemory (BitVec 64)]
    (published : NullPublished flags hash key s call result ended)
    (source : NullSource hash ended.mem) : NullLiteralFrame hash ended.mem := by
  obtain ⟨head, _, exit, fields, _, last, main, depth, charged, _⟩ := published.original
  refine ⟨source, exit.image, ⟨s.regs, exit.kept⟩, fields.1, depth, charged,
    ?_, last, exit.slot, main.trans head, fields.2.2.2, exit.one, exit.alt, exit.last⟩
  rw [fields.2.1, ← published.inputs.2.2.2, published.flagsWord, minimalClear]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
