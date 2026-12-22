import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdFrame

/-!
  # The two RV64 Core hash computations on the same key

  The interpreter reaches the SHA method before any choice
  of scratch. Each next state depends only on the responses
  so far. Both constructors execute their linked code.

  Checked claims:
  * The caller resumes with HASH160 of the second unlocking push.
  * Its temporary vector and its three live stack items are disjoint.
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

/-- The interpreter resumes after Finalize with the local result vector,
all original stack items and the same executable text. -/
def Hashed (signature key : List UInt8) (ptr address array fresh : Word) (out : State) : Prop :=
  out.pc = coreRV64EvalScriptBase + 13070 ∧ out.regs 2 = child sp ∧
  Core.Output.Holds out.mem (child sp + 816) (reader 20) (reader 20 + 20)
    (Hash160.hash160 key) ∧
  Core.Heap.Fresh (Eval.Payload.Sequence.protect live
    [(ptr, signature), (address, key), (fresh, key)] array 4)
    permissions.readable permissions.writable 0 0 (reader 20) 20 ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript out.mem ∧
  TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size ∧
  ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Inherited permissions live out.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- For every fourth response the caller receives the expected
20-byte digest and can continue at the linked return site. -/
theorem RipemdFinalizing.hashed (entry : RipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    Hashed signature key ptr address array fresh (ripemdFinalized fourth t) := by
  have start := entry.1.1.1.writing
  have facts := entry
  obtain ⟨_, _, _, _, _, link, top, _⟩ := facts
  exact ⟨link, top, entry.holds fourth, start.destination, entry.image fourth, start.exec,
    entry.stack fourth⟩

/-- A single linked path through both constructors and four method
calls, with independent scratch per response. The next proof can
extend the final state without selecting a different path. -/
def HashThrough (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  ∃ ptr address array fresh x, Writing sig hash signature key ptr address array fresh x ∧
    ∀ one, ∃ z, Finalizing sig hash signature key ptr address array fresh one x z ∧
      ∀ two, ∃ v w u, RipemdWriting sig hash signature key ptr address array fresh
        one two x z v w u ∧
        ∀ three, ∃ t, RipemdFinalizing sig hash signature key ptr address array fresh
          one two three x z v w u t ∧
          ∀ fourth, let out := ripemdFinalized fourth t
            Hashed signature key ptr address array fresh out ∧ next ptr address array fresh x out

/-- Each selected two-push unlocking script reaches the return
from the last crypto service with its own HASH160 result, for
arbitrary and independent scratch choices on all four calls. -/
theorem hashReturned {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ _ _ _ _ => True) := by
  obtain ⟨ptr, address, array, fresh, x, start⟩ := callWrite seq pk size
  refine ⟨ptr, address, array, fresh, x, start, fun one => ?_⟩
  obtain ⟨z, fin⟩ := start.finalizing one
  refine ⟨z, fin, fun two => ?_⟩
  obtain ⟨v, ctor⟩ := fin.ripemd two
  obtain ⟨w, u, invoke⟩ := ctor.write
  refine ⟨v, w, u, invoke, fun three => ?_⟩
  obtain ⟨t, final⟩ := invoke.finalizing three
  exact ⟨t, final, fun fourth => ⟨final.hashed fourth, trivial⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
