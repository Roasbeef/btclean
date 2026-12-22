import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashExtend
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralReady
import BtcLean.Impl.ISA.X86.VerifyUnlockCapacity

/-!
  # The original locking bytes after flagged HASH160

  The existing reader contract uses a zero-flag invocation to
  identify the loaded script and executable images. Its external
  ranges exclude the caller frame, both stacks and all private
  scratch. Equality on just those reads transfers the contract.
  Control words and saved registers come from the flagged call.

  Checked claims:
  * The full execution through digest publication preserves external reads.
  * The same installed scripts satisfy the existing reader source contract.
  * The consensus flag projection leaves the MINIMALDATA policy bit clear.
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
theorem Published.external (published : Published flags hash signature key ptr address s
      call result ended)
    (h : AtHash flags m sig hash signature key ptr address s t u v)
    (writer : Writer hash signature key ptr address v back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (a : Word) (n : Nat) (safe : External a n) : readLE ended.mem a n = readLE m a n := by
  have effects := writer.frame.extend (ripemd := ripemd) (result := result)
    sha.effects ripe.effects
  have writes := h.2.1.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have frame := safe.1.2.2.1
  rw [published.toHashComplete.external safe,
    effects _ _ safe.2 (frame.storeField 960 784 (by decide))
      (bufferAway (digestSpaceOnly h.space) safe.1.1),
    writes.externalRead (Eval.Numeric.childGap h.1.lock.inputs.copy.depth safe.1.2.1)
      (stackPrefix frame (by decide)), h.1.reads _ _ safe.1]
  exact h.1.lock.frame.1 _ _ safe.1

/-- Equality on external reads alone identifies the original script
and images, independently of the actual invocation's flag word. -/
theorem literalSource [supplied : Core.CallerMemory (BitVec 64)]
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (keep : ∀ a n, External a n → readLE m a n =
      readLE (Split.memory input.scriptSig.code.val coin.output.scriptPubKey.code.val) a n) :
    Source hash m := by
  obtain ⟨old, count, p, q, y, path, _⟩ := KeyHash.reach seq pk size
  have depth := path.capacity rfl
  subst count
  obtain ⟨_, ref, _, _, lock, _⟩ := path
  rw [pk] at keep
  exact ⟨input.scriptSig.code.val, left.data, right.data, p, q, old, ref, lock,
    fun a n gap => (keep a n gap.outer).trans (lock.frame.1 a n gap.1).symm⟩

private theorem minimalClear (flags : Script.Flags) : Spend.coreFlagWord flags &&& 64 = 0 := by
  have clear := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.2
  have mask : (~~~(0x20e15 : BitVec 32) &&& 64) = 64 := by decide
  calc
    _ = Spend.coreFlagWord flags &&& (~~~(0x20e15 : BitVec 32) &&& 64) := by rw [mask]
    _ = 0 := by rw [← BitVec.and_assoc, clear]; decide

/-- The two charged operations leave the original locking interpreter
at the 20-byte push with its checked policy and caller frame. -/
theorem Published.literalFrame [supplied : Core.CallerMemory (BitVec 64)]
    (published : Published flags hash signature key ptr address s call result ended)
    (source : Source hash ended.mem) : LiteralFrame hash ended.mem := by
  obtain ⟨head, _, exit, fields, _, last, main, depth, charged, _⟩ := published.original
  refine ⟨source, exit.image, ⟨s.regs, exit.kept⟩, fields.1, depth, charged,
    ?_, last, exit.slot, main.trans head, fields.2.2.2, exit.one, exit.alt, exit.last⟩
  rw [fields.2.1, ← published.inputs.2.2.2, published.flagsWord, minimalClear]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
