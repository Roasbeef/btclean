import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualCall
import BtcLean.Impl.ISA.RV64.EvalEqualBit

/-!
  # The RV64 Core key hash comparison result

  The equality bit comes from the returned C int. The comparison
  contract constrains only its sign, argument bytes and ABI frame.

  Checked claims:
  * Every permitted response sets the same equality bit.
  * The two operands remain live until the checked release path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the first pop the equality bit describes the original
key and commitment. Both operands still occupy their slots. -/
def Compared (hash signature key : List UInt8) (ptr address array : Word) (u : State)
    (ctx : LoopFrame := plainLoop) : Prop :=
  u.pc = coreRV64EvalScriptBase + 6194 ∧
  u.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
  u.regs 25 = array ∧ u.regs 26 = array + 96 ∧
  u.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  readLE u.mem (child sp + 204) 4 = 136 ∧
  Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
  Active hash (hashItems ptr address signature key hash) array 3 3 (0x10000 + 24) u ctx

/-- For every sign-extended comparison reply, the interpreter
sets s0 to one exactly when the computed key digest matches the
locking script. No caller-saved register is assumed preserved. -/
theorem AtCompare.test {ctx : LoopFrame}
    (call : AtCompare hash signature key ptr address array s ctx)
    (size : hash.length = 20) (reply : Memcmp.Reply 20 s t) :
    CheckedArrives permissions t
      (fun u => Compared hash signature key ptr address array u ctx) := by
  obtain ⟨_, link, left, right, start, stop, inv, code, empty, state⟩ := call
  obtain ⟨digest, literal⟩ := state.pair size
  have zero : t.regs 10 = 0 ↔ Hash160.hash160 key = hash :=
    reply.zero (Hash160.hash160_length key) size
      (by rw [left]; exact digest.2) (by rw [right]; exact literal.2)
  have keep := reply.2.2.1
  have loop : LoopRegs s.regs t.regs := by
    intro j hj
    apply keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  have prior := state.preserved reply.2.1 loop
  obtain ⟨image, ex⟩ := prior.image.interpreter size
  obtain ⟨u, path, pc, bit, rst, cur, kept, saved, mem⟩ :=
    Eval.Equal.equalityBit (r := t.regs) image ex
  rw [← link, ← reply.1] at path
  have same := mem.trans reply.2.1
  refine ⟨u, path, pc, ?_, rst.trans ((keep 25 (by decide)).trans start),
    cur.trans ((keep 26 (by decide)).trans stop), kept.trans ((keep 20 (by decide)).trans inv),
    same.symm ▸ code, same.symm ▸ empty,
    prior.preserved mem saved⟩
  simpa only [zero] using bit

/-- On every choice of scratch memory for all four hash calls,
Core compares the computed key digest with the selected 20 bytes.
The actual comparison admits a reply, and every valid reply
reaches the same equality decision. -/
theorem compareCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ z call, PushedCommitment hash signature.data key.data ptr address array fresh out z ∧
          CheckedTrace permissions z call ∧
          AtCompare hash signature.data key.data ptr address array call ∧
          (∃ t, Memcmp.Reply 20 call t) ∧
          ∀ t, Memcmp.Reply 20 call t →
            CheckedArrives permissions t
              (fun u => Compared hash signature.data key.data ptr address array u)) := by
  apply HashThrough.continueWith (equalEntry seq pk size)
  rintro ptr address array fresh _ out _ _ ⟨z, push, s, run, entered⟩
  obtain ⟨call, path, reached⟩ := entered.compare size push.array_eq
  exact ⟨z, call, push, run.trans path, reached, Memcmp.possible 20 call,
    fun _ reply => reached.test size reply⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
