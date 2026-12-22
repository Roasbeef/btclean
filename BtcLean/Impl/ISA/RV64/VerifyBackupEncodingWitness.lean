import BtcLean.Impl.ISA.RV64.VerifyBackupRejectWitness
import BtcLean.Impl.ISA.RV64.VerifyBackupSelectedEncoding

/-!
  # One checked path to the RV64 signature encoding decision

  Choose one reply at each digest and comparison service. The selected
  postcondition retains those same intermediate states when it enters
  CHECKSIG and when the signature helper returns or dispatches.

  Checked claims:
  * Every all-replies encoding proof has an actual linked execution witness.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

variable {signature key : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}

open KeyHash (AtEncoding EqualSuccess Entered)

/-- The commitment reply, CHECKSIG call and signature encoding outcome
belong to a single path through the original locking invocation. -/
def ReachedEncoding [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (signature key : Script.Token) (ptr address array fresh : Word)
    (s t out w z first site result : State) : Prop :=
  ∃ u v y, ReachedDecisionAt flags sig hash signature key ptr address array fresh s t out w u v ∧
    EqualSuccess hash signature.data key.data ptr address array v y (lockingFrame flags s w) ∧
    CheckedTrace permissions y z ∧
    Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w) ∧
    AtEncoding hash signature.data key.data ptr address array z first site
      (lockingFrame flags s w) ∧
    EncodingResult flags hash signature.data key.data ptr address array first site result

/-- Each universal encoding proof supplies a concrete invocation of
the very same postcondition, with all six states still available. -/
theorem EncodingThrough.witness [Core.CallerMemory (BitVec 64)]
    {next : State → State → State → State → State → State → Prop}
    (h : EncodingThrough flags sig hash signature key ptr address array fresh s t next) :
    ∃ out w z first site result, ReachedEncoding flags sig hash signature key ptr address array
        fresh s t out w z first site result ∧ next out w z first site result := by
  unfold EncodingThrough CheckSigThrough at h
  obtain ⟨out, w, u, v, seen, y, z, pass, trace, start, first, site, result,
      invoked, decision, post⟩ := h.witness
  exact ⟨out, w, z, first, site, result,
    ⟨u, v, y, seen, pass, trace, start, invoked, decision⟩, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
