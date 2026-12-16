import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRejectAll

/-!
  # A joint RV64 return after an ordinary parser failure

  A checked invocation supplies the caller through the hash
  epilogue. The actual failed parser response then determines
  the helper result and the public status for the same checker.

  Checked claims:
  * The original caller recovers its saved registers and return address.
  * The reached public result is zero and its status is two.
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

/-- A failed parser run reaches the public return with its original
signing caller, actual returned digest and zero verifier bit. -/
structure AllRejection (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (coin : Coin) (hash signature key : List UInt8) (final : State) : Prop where
  /-- Both stages use the same hash return and the same failed parser response. -/
  path : let _ := caller tx i coin
         ∃ ptr address array s t w entry x v p y,
           HashCaller tx i coin hash signature key ptr address array s t w entry ∧
           SelectedHash tx i coin hash signature 1 entry ∧ localTest entry = false ∧
           MessagePost entry x (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i 1) ∧
           returnedTest x = false ∧ ParseRejection encode signature key x v p y ∧
           AfterVerifier hash signature key ptr address array t w y false final
  /-- The original caller recovers its saved registers. -/
  restored : GetOp.Restored regs final.regs
  /-- The checked return reports false with the evaluation error. -/
  result : final.pc = 0x6200 ∧ final.regs 10 = 0 ∧
    (readLE final.mem 0x4000 4).truncate 32 = 2

/-- Instantiating the measured signing and parser responses gives
an execution returning zero and status two to the public caller. -/
theorem RejectsAll.witness (h : RejectsAll encode tx i input coin hash signature key false)
    (shape : Spend.HasKeyShape key.data) :
    ∃ final, AllRejection encode tx i coin hash signature.data key.data final := by
  let _ := caller tx i coin
  obtain ⟨seq, _, run⟩ := h
  obtain ⟨ptr, address, array, s, t, w, entry, x, history, origin, check, post, test, next⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨failed, finish⟩ := next history
  have bound := keyCopyLength shape
  obtain ⟨v, p, y, parsed⟩ := failed.witness (by omega)
  obtain ⟨final, after⟩ := finish v p y parsed.1 parsed.2.2.1
  have chain := after
  obtain ⟨_, _, _, _, _, exit⟩ := chain
  exact ⟨final, ⟨ptr, address, array, s, t, w, entry, x, v, p, y, history, origin, check,
    post, test, parsed, after⟩, exit.2.2.1, exit.2.1, exit.2.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
