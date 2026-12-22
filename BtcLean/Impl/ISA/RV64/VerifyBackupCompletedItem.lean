import BtcLean.Impl.ISA.RV64.VerifyBackupResultTrue
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodReplies
import BtcLean.Impl.ISA.RV64.VerifyBackupEncodingWitness

/-!
  # The selected RV64 signature result reaches the public ABI

  Checked claims:
  * The concrete parser reply produces the same byte the interpreter publishes.
  * The original flag and witness values select the final returned verdict and status.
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

/-- The first failed check after successful script execution determines
whether Core publishes EVAL_FALSE or a witness result. -/
def pushStatus (ok yes : Bool) : Word := if ok then finalCode yes else 2

/-- A concrete helper result, interpreter return, optional copy release
and public return all refer to one execution. -/
def CompletedItem [Core.CallerMemory (BitVec 64)]
    (flags : Flags) (hash left right : List UInt8) (ptr address : Word)
    (s final : State) (empty ok yes : Bool) (result : State) : Prop :=
  ∃ out, ResultExit flags hash left right ptr address s final out empty ok ∧
    ResultReturned flags left right ok (if yes then 1 else 0) (pushStatus ok yes) out result

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The selected witness cannot rescue a false signature. After a true
signature its emptiness determines the final verdict when witness is on. -/
theorem ResultExit.finish (h : ResultExit flags hash left right ptr address s v out empty ok)
    (size : hash.length = 20) (small : left.length ≤ 520) (bound : right.length ≤ 520)
    (source : s.regs 18 = 0x4900) (valid : flags.witness = true → flags.p2sh = true)
    (agrees : (ok && (!flags.witness || empty)) = yes) :
    ∃ result, ResultReturned flags left right ok (if yes then 1 else 0)
      (pushStatus ok yes) out result := by
  subst yes
  cases ok
  · exact h.finishFalse size small bound
  have eq : (true && (!flags.witness || empty)) = (!(flags.witness && !empty)) := by
    cases flags.witness <;> cases empty <;> rfl
  rw [eq]
  exact h.finishTrue size small bound source valid

/-- A reached signature encoding test includes the original loaded
HASH160 result and the two checked operand transfers. -/
theorem ReachedEncoding.origin
    (seen : ReachedEncoding flags sig hash signature key ptr address array fresh
      s t raw w z first site v)
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (size : hash.length = 20) :
    HandlerHistory sig hash signature.data key.data ptr address array fresh raw := by
  obtain ⟨_, _, _, ⟨_, _, _, _, digest, _⟩, _⟩ := seen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, done⟩ := digest
  exact h.history size done

/-- At least one actual parser path leads to the checked helper byte,
then to the public decision on the same selected witness. -/
theorem MethodReplies.complete
    (replies : MethodReplies encode compact flags hash signature.data key.data
      ptr address array s first v x empty ok)
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seen : ReachedEncoding flags sig hash signature key ptr address array fresh
      s t raw w z first site v)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20)
    (good : Spend.HasKeyShape key.data) (valid : flags.witness = true → flags.p2sh = true)
    (agrees : (ok && (!flags.witness || empty)) = yes) :
    ∃ y final result,
      ReplyHistory encode compact signature.data key.data x y ok ∧
      MethodResult flags hash signature.data key.data ptr address array s first v y empty ok
        final ∧
      CompletedItem flags hash signature.data key.data ptr address s final empty ok yes
        result := by
  obtain ⟨y, final, history, reply⟩ := replies.witness good
  have small := (seq.bounds signature (by simp)).2
  have bound := (seq.bounds key (by simp)).2
  obtain ⟨_, z, depth⟩ := reply.depth (seen.origin h size) small bound size
  obtain ⟨out, exit⟩ := depth.exit small bound size
  obtain ⟨result, done⟩ := exit.finish size small bound h.lock.witness valid agrees
  exact ⟨y, final, result, history, reply, out, exit, done⟩

/-- The public caller receives this Boolean and its exact status, with
the original link and saved registers restored. -/
theorem CompletedItem.observe (done : CompletedItem flags hash left right ptr address
    s final empty ok yes result) :
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = (if yes then 1 else 0) ∧
    (readLE result.mem 0x4000 4).truncate 32 = (pushStatus ok yes).truncate 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pc, restore, answer, status, _⟩ := done
  exact ⟨pc, restore, answer, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
