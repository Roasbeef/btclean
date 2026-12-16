import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicAll

/-!
  # A joint RV64 witness for the ordinary public return

  Choose one response at each measured request in the original
  prefix, signing calls and verifier. The caller at the hash entry
  determines the arguments of both the verifier and the helper.

  Checked claims:
  * A single admitted chain reaches the original return address.
  * The Boolean and status word agree with the computed verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}

open BtcLean.Secp256k1
open Core.SecpParse (Faithful Pair32)
open VerifySequenceFixture (regs)
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {p n o final : State}

/-- The checked hash caller, returned operands, verifier responses
and interpreter exit meet at the same states and yield both public fields. -/
structure AllPairResult (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (hash signature key left right : List UInt8)
    (verdict : Bool) (final : State) : Prop where
  /-- The verifier consumes the operands from this checker's signing return. -/
  path : let _ := caller tx i coin
         ∃ ptr address array s t w entry x v p n o,
           HashCaller tx i coin hash signature key ptr address array s t w entry ∧
           SelectedHash tx i coin hash signature 1 entry ∧ localTest entry = verdict ∧
           MessagePost entry x (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i 1) ∧
           returnedTest x = verdict ∧
           VerifiedRun encode sig signature key left right x v p n o verdict ∧
           AfterVerifier hash signature key ptr address array t w o verdict final
  /-- The actual return restores the caller and exposes the Boolean and status. -/
  result : final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
    final.regs 10 = (if verdict then 1 else 0) ∧
    (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2)

/-- One choice of admitted responses reaches the checked public
return with the original caller and both result fields. -/
theorem PublicAll.witness
    (h : PublicAll encode sig tx i input coin hash signature key left right verdict) :
    ∃ final, AllPairResult encode sig tx i coin hash signature.data key.data left right
      verdict final ∧ final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if verdict then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2) := by
  let _ := caller tx i coin
  obtain ⟨seq, _, run⟩ := h
  obtain ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test, next⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨v, p, verified, finish⟩ := next history
  obtain ⟨n, o, actual⟩ := verified.witness
  obtain ⟨final, after⟩ := finish n o actual
  have chain := after
  obtain ⟨_, _, _, _, _, exit⟩ := chain
  exact ⟨final, ⟨⟨ptr, address, array, s, t, w, entry, x, v, p, n, o,
    history, origin, check, post, test, actual, after⟩, exit.2⟩, exit.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
