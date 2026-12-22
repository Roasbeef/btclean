import BtcLean.Impl.ISA.RV64.VerifyBackupCompletedItem
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerInspect

/-!
  # The RV64 checker rejects an unsupported public-key shape

  Checked claims:
  * A nonempty key of the wrong size returns zero at the linked helper.
  * The frame and the original consensus flags survive this early return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {yes : Bool} {raw : State}

open BtcLean.Impl.ISA.EvalImages
open KeyHash (FullReads)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A key with an unsupported serialized size returns zero before
allocating a signature buffer or calling SignatureHash. -/
theorem rejectShape
    (entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array
      first.regs site v)
    (size : hash.length = 20) (pos : 0 < right.length) (bound : right.length ≤ 520)
    (bad : ¬ Spend.HasKeyShape right) :
    Returns permissions v (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 530 ∧ u.regs 10 = 0 ∧
      GetOp.Restored v.regs u.regs ∧
      KeyHash.CheckLive array u.regs (KeyHash.Bip66.argument flags) ∧ u.regs 24 = 1 ∧
      Framed v.mem u.mem deleteFrame 224 ∧
      KeyHash.CodeMemory hash left right ptr address array first.regs u.mem) := by
  have ready : KeyHash.CheckerReady hash left right ptr address array first.regs v
      (KeyHash.Bip66.argument flags) :=
    ⟨entered.pc, entered.args, entered.mapped, entered.access, entered.memory⟩
  cases right with
  | nil => simp at pos
  | cons tag rest =>
    obtain ⟨a, path, pc, regs, _, saved, frame, inputs⟩ := ready.inspect size bound
    rw [Spend.HasKeyShape] at bad
    rw [ite_eq_right bad] at pc
    obtain ⟨link, _, _, _, _, _, one, live⟩ := ready.args
    obtain ⟨pre, u, trace, decoded, step, loc, keep, result, mem⟩ :=
      KeyHash.returnBadKey (path.mapped ready.mapped ready.access.2) ready.access regs saved
        live.1 (by rw [link]; decide) inputs.guard
    rw [← pc] at trace
    have s8 : u.regs 24 = v.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨pre, u, path.trans trace, decoded, step, loc.trans link, result, keep,
      live.restored keep, s8.trans one, mem.symm ▸ frame, mem.symm ▸ inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
