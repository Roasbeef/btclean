import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCheckerReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # The RV64 checker that called the regular signing writer

  Each admitted CHECKSIG operand prefix determines the stack
  frame, method and signing transaction. The witness follows
  that caller through both counted vectors and both finalizers.

  Checked claims:
  * The reached hash return belongs to the earlier checker and object allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
variable {tx : Tx} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {size : hash.length = 20} {verdict : Bool}
  {P Q : State → State → Prop}
open Core.Legacy (outputCount)
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z : State}

/-- The checker that called SignatureHash, with both objects and
space for the interpreter result from the original operand setup. -/
structure HashCaller (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (ptr address array : Word) (s t w entry : State) : Prop where
  /-- The array belongs to the reached four-slot allocation. -/
  headersAt : array = headers 4
  /-- The result byte will fit outside all live operands. -/
  space : Core.Heap.Fresh (retained ptr address array signature key)
    permissions.readable permissions.writable 0 0 (payload 2) 1
  /-- The checked caller, grant and copy lead to this exact signing entry. -/
  path : let _ := caller tx i coin
         ∃ a b, AtChecker hash signature key ptr address array s t w ∧
           CheckerAllocated hash signature key ptr address array t.regs w a ∧
           CheckerTransferred hash signature key ptr address array t.regs w.regs a b ∧
           AtSignatureHash hash signature key ptr address array t.regs w.regs method b entry

/-- Selecting an admitted response at each request reaches a hash
return for every original CHECKSIG prefix, with the actual caller
and any continuation property at that return. -/
theorem HashThrough.withCaller
    (h : HashThrough tx i coin input hash token key method size verdict P)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key]) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      token.data key.data fun ptr address array s =>
        ∃ t w entry out,
          HashCaller tx i coin hash token.data key.data method ptr address array s t w entry ∧
          SelectedHash tx i coin hash token.data method entry ∧ localTest entry = verdict ∧
          MessagePost entry out
            (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) ∧
          P entry out := by
  let supplied := caller tx i coin
  have sa := (seq.bounds token (by simp)).2
  have kb := (seq.bounds key (by simp)).2
  dsimp only [HashThrough, MessageThrough, OutputsThrough, OutputCountThrough, InputsThrough,
    CountThrough, VersionThrough, CheckSigThrough] at h ⊢
  apply OperandsThrough.extend h
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, site, t, w, a, b, entry, _, checker, grant, copy, call,
      selected, checked, _, _, _, _, _, _, ⟨back, reply⟩, post⟩
  obtain ⟨_, _, _, count⟩ := post back reply
  obtain ⟨_, _, _, _, _, _, _, _, rows⟩ := count.witness
  obtain ⟨_, _, _, _, _, _, counted⟩ := rows.witness
  obtain ⟨_, _, _, _, _, outputs⟩ := counted.witness
  obtain ⟨_, _, _, locked⟩ := outputs.witness
  obtain ⟨_, _, _, _, _, tagged⟩ := locked.witness
  obtain ⟨_, _, _, _, _, _, _, hashed⟩ := tagged.witness
  obtain ⟨result, _, done⟩ := hashed.witness
  exact ⟨d, e, s, test, pass, path, site, t, w, entry, result,
    ⟨(origin.reuse sa kb).1, origin.booleanSpace sa kb, a, b, checker, grant, copy, call⟩,
    selected, checked, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
