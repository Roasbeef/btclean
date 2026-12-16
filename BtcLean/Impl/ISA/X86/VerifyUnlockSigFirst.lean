import BtcLean.Impl.ISA.X86.VerifyUnlockSigInsert

/-!
  # The first signature insertion from the selected scripts

  The original pair of pushes fixes the signature and public key.
  The checked comparison and all earlier hash choices are the same
  choices that delivered those operands to the builder.

  Checked claims:
  * The actual byte and inline argument have the required access.
  * Every admitted continuation reaches the selected insert call.
  * There exists such a call for every matching script pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before s z : State}

open Eval.Signature

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder calls the mapped insert routine with an empty script,
its start as the insertion point and a readable marker reference. -/
theorem SignatureInsert.arguments
    (h : SignatureInsert hash signature key array ptr address v u entry s t z) :
    z.pc = coreAMD64PrevectorInsertBase ∧
      UserSpan permissions.executable coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert.size ∧
      z.regs 7 = helperSP + 80 ∧ z.regs 6 = z.regs 7 ∧
      UserSpan permissions.readable (z.regs 7) 32 ∧
      UserSpan permissions.writable (z.regs 7) 32 ∧
      UserSpan permissions.readable (z.regs 2) 1 ∧
      readLE z.mem (z.regs 4) 8 = coreAMD64BuildSignatureScriptBase +
        continuation signature.length := by
  obtain ⟨first, second, byte⟩ := h.called.args
  have obj := first.trans h.start.path.args.1
  refine ⟨h.called.pc, executable (by decide) (by decide +kernel), obj,
    second.trans first.symm, ?_, ?_, ?_, h.called.link⟩
  · rw [obj]
    exact readable (by decide)
  · rw [obj]
    exact writable (by decide) (by decide)
  rw [byte, markerOffset]
  split_ifs <;> exact readable (by decide)

/-- Matching scripts follow the checked base-version operator to its
first insertion for every earlier hash and comparison response. -/
theorem reachSignatureInsert {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z,
        SignatureInsert hash signature.data key.data array ptr address target u entry s t z) := by
  apply (reachSignatureBuilder seq pk size same).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨entry, s, t, h⟩
  exact ⟨entry, s, t, h.insert size (seq.bounds signature (by simp)).2⟩

/-- A matching pair has a concrete insertion state with the expected
first marker, with no assumed builder result or checker implementation. -/
theorem existsSignatureInsert {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry s t z,
      SignatureInsert hash signature.data key.data array ptr address target u entry s t z := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachSignatureInsert seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
