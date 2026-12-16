import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCheckerReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # Connecting a reached RV64 hash caller to its return

  The interpreter retains the two original stack items and room
  for a Boolean. Each reached hash entry is backed by the checker
  call, signature allocation and transfer from that interpreter.
  The execution witness must return to this very caller.

  Checked claims:
  * Every original CHECKSIG history has a joint execution to the hash return.
  * The earlier caller and result allocation facts remain available.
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


/-- The checker that called SignatureHash, with both objects and
space for the interpreter result from the original operand setup. -/
structure HashCaller (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (ptr address array : Word) (s t w entry : State) : Prop where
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
           AtSignatureHash hash signature key ptr address array t.regs w.regs 1 b entry

/-- Selecting an admitted response at each request reaches a hash
return for every original CHECKSIG prefix, with the actual caller
and any continuation property at that return. -/
theorem HashThrough.withCaller (h : HashThrough tx i coin input hash signature key size verdict P)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key]) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      signature.data key.data fun ptr address array s =>
        ∃ t w entry out,
          HashCaller tx i coin hash signature.data key.data ptr address array s t w entry ∧
          SelectedHash tx i coin hash signature.data 1 entry ∧ localTest entry = verdict ∧
          MessagePost entry out
            (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1) ∧
          P entry out := by
  let supplied := caller tx i coin
  have sa := (seq.bounds signature (by simp)).2
  have kb := (seq.bounds key (by simp)).2
  dsimp only [HashThrough, MessageThrough, OutputsThrough, OutputCountThrough, InputsThrough,
    SelectedThrough, CountThrough, VersionThrough, CheckSigThrough] at h ⊢
  apply OperandsThrough.extend h
  rintro ptr address array fresh out z cmp after prior _ origin _ _ _ _ _
    ⟨d, e, s, test, pass, path, site, t, w, a, b, entry, _, checker, grant, copy, call,
      selected, checked, _, _, _, _, _, _, ⟨back, reply⟩, post⟩
  obtain ⟨_, _, _, count⟩ := post back reply
  obtain ⟨_, _, _, _, _, _, _, _, rows⟩ := count.witness
  obtain ⟨_, _, pair⟩ := rows.witness
  obtain ⟨_, _, _, _, _, second⟩ := WriteThrough.witness pair
  obtain ⟨_, _, _, _, _, _, _, write⟩ := second.witness
  obtain ⟨_, following⟩ := write.witness
  obtain ⟨_, _, _, _, _, _, counted⟩ := following.witness
  obtain ⟨_, _, _, _, _, outputs⟩ := counted.witness
  obtain ⟨_, _, _, locked⟩ := outputs.witness
  obtain ⟨_, _, _, _, _, tagged⟩ := locked.witness
  obtain ⟨_, _, _, _, _, _, _, hashed⟩ := tagged.witness
  obtain ⟨result, _, done⟩ := hashed.witness
  exact ⟨d, e, s, test, pass, path, site, t, w, entry, result,
    ⟨(origin.reuse sa kb).1, origin.booleanSpace sa kb, a, b, checker, grant, copy, call⟩,
    selected, checked, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
