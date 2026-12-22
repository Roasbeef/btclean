import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyAfter

/-!
  # The selected RV64 SIGHASH_SINGLE return

  When the selected input has no corresponding output, the comparison
  sends control to the linked constant copy. The same call then
  returns through the guard check to the original signature checker.

  Checked claims:
  * The checked trace, service response and RET share one actual state.
  * The bytes at the returned address equal the independent legacy digest.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

/-- The constant path consists of checked instructions, the specified
copy response, and a checked return ending at the stated output. -/
def SinglePath (body : TxBody) (i : Nat) (method : UInt8) (s t : State) : Prop :=
  ∃ a b, AtHashChoice body i method s a ∧ ConstantCopied a b ∧
    Returns permissions b (fun out => out = t)

/-- The missing output branch copies the constant result and returns to
the actual checker once the transaction and method have selected it. -/
theorem AtSignatureHash.singleFrom [supplied : Core.CallerMemory (BitVec 64)]
    {a : State}
    (h : AtSignatureHash hash signature key ptr address array
      r q method s t)
    (choice : AtHashChoice tx.body i method t a) (size : hash.length = 20)
    (single : isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    ∃ out, SinglePath tx.body i method t out ∧
      HashPost t out (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i
        method.toUInt32) := by
  have site := choice.pc
  rw [hashDestination, ite_eq_left ⟨single, missing⟩] at site
  have image := h.memory.inputs.image
  obtain ⟨top, _, _, _, _, _, dest, _⟩ := choice.regs
  obtain ⟨b, copied⟩ := copyLegacyOne (image.trace choice.path) size site top
    (dest.trans h.args.2.2.1)
  obtain ⟨before, out, ran, ret, step, post⟩ :=
    copied.finish choice image size h.args h.memory.inputs.guard
  rw [Script.Sighash.legacy_single_bug _ _ single missing]
  exact ⟨out, ⟨a, b, choice, copied, before, out, ran, ret, step, rfl⟩, post⟩

/-- On a selected missing-output SINGLE call the actual callee returns
the legacy digest to the checker and preserves the caller's other bytes. -/
theorem AtSignatureHash.single
    (h : AtSignatureHash (supplied := caller tx i coin) hash signature key ptr address array
      r q method s t) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20)
    (single : isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    ∃ out, SinglePath tx.body i method t out ∧
      HashPost t out (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i
        method.toUInt32) := by
  let supplied := caller tx i coin
  obtain ⟨_, choice⟩ := h.choose limits selected size
  exact h.singleFrom choice size single missing

/-- The result pointer returned in register ten selects exactly the
32 bytes of the computed digest. -/
theorem HashPost.digest {digest : Hash256} (h : HashPost s t digest) :
    ShaReply.argument t.mem (t.regs 10) 32 = digest.bytes := by
  have size : digest.bytes.length = 32 := digest.2
  rw [h.result]
  exact ShaReply.reads (by rw [size]; rfl) (by omega) h.bytes.contents

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
