import BtcLean.Impl.ISA.RV64.VerifyKeyHashCodeMemory

/-!
  # The RV64 legacy checker before encoding tests

  The two vector arguments and the ECDSA method pointer are recovered
  from the same state as the script prepared by the deletion routine.
  The signature checker itself has not executed yet.

  Checked claims:
  * reachEncodingSite includes the cleanup path and relocated method.
  * existsEncodingSite realizes that state for every matching key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller has discarded the temporary pattern and retained the
original checker, script code, key and signature in the reached state. -/
structure AtEncoding (hash signature key : List UInt8) (ptr address array : Word)
    (s t u : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The same call reaches the builder, deletion routine and cleanup. -/
  path : ∃ data b out a back,
    BuiltPush hash signature key ptr address array data s t b out ctx ∧
    AtDelete array out a ctx.flags ∧ Deleted hash signature a back ∧
    Cleaned array data (Script.pushEncoding signature).length back u ctx.flags
  /-- The linked instruction will prepare the signature test. -/
  pc : u.pc = coreRV64EvalCheckSigBase + 484
  /-- This execution uses the actual interpreter arguments. -/
  live : CheckLive array u.regs ctx.flags
  /-- The two vectors are intact and the locking object has the actual script code. -/
  memory : CodeMemory hash signature key ptr address array t.regs u.mem
  /-- The two virtual method slots are loaded from the pinned relocations. -/
  checker : readLE u.mem 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16 ∧
    readLE u.mem (coreRV64TransactionCheckerVTableBase + 16) 8 = coreRV64CheckECDSASignatureBase ∧
    readLE u.mem (coreRV64TransactionCheckerVTableBase + 16 + 48) 8 = 0x64ed34

/-- Every matching spend reaches the encoding site with its original
arguments and independent script code after releasing any allocation. -/
theorem reachEncodingSite {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t u,
        AtEncoding hash signature.data key.data ptr address array s t u) := by
  apply (reachDeleted seq pk size matchKey).extend
  rintro ptr address array s _ ⟨data, t, b, out, a, back, h, call, del⟩
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨u, clean⟩ := del.cleanup call (h.inputs call bound).size size bound
  have memory : CodeMemory hash signature.data key.data ptr address array t.regs u.mem := by
    rw [clean.mem]
    exact del.codeMemory h call size bound
  exact ⟨t, u, ⟨data, b, out, a, back, h, call, del, clean⟩, clean.pc, clean.live, memory,
    memory.image.checker size⟩

/-- There is a concrete path from the original call to signature
encoding with the checker and both method addresses in memory. -/
theorem existsEncodingSite {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t u, AtEncoding hash signature.data key.data ptr address array s t u :=
  (reachEncodingSite seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
