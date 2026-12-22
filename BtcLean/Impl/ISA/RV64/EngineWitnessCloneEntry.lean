import BtcLean.Impl.ISA.RV64.EngineWitnessCloneSlots
import BtcLean.Impl.ISA.Spend.TxBuffers

/-!
  # Entering the linked RV64 shallow transaction copy

  Checked claims:
  * The copy starts under the original permissions, with the selected
    transaction, both script forms and all retained linked words.
  * The current heap fits below every proposed copy allocation.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The inputs and layout at the copy's actual entry, before any new allocation. -/
structure CloneAt (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word)
    (code : List UInt8) (t c : State) : Prop where
  /-- The call starts at the filter return. -/
  call : CloneCall t c
  /-- The argument reaches all original records and their scripts. -/
  tx : TxFixture.BodyAt c.mem (c.regs 10) i body
  /-- The signing caller still has the selected script, method and index. -/
  slots : CloneSlots ptr code.length i method c.mem
  /-- All signing bytes agree with the separator-free script. -/
  program : ∀ k (hk : k < code.length), c.mem (ptr + word k) = code[k].toBitVec
  /-- The goroutine's bound has not changed. -/
  guard : readLE c.mem (0x6000 + 16) 8 = 0x7000
  /-- The write barrier remains disabled in this execution. -/
  disabled : readLE c.mem btcdRV64Barrier 4 = 0
  /-- The called helper is executable in the preserved client text. -/
  clone : Loaded live old c.mem btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
    (TextAccess permissions btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
  /-- The allocator and its trampoline are available to this caller. -/
  stack : StackSetup permissions live old c.mem
  /-- The signing caller is executable on return. -/
  signing : Loaded live old c.mem btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash
    (TextAccess permissions btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
  /-- Only earlier permissions apply. Each future span would be fresh. -/
  space : TxCopy.Buffers permissions body

/-- The installed signing layout reaches the transaction clone on the selected body. -/
theorem StripReturned.enterCloneOfLayout {source : Memory} (exit : StripReturned (u.regs 10)
    (keyHashCode h signature.data) v t) (cut : SigningCut u v 116)
    (entry : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h) :
    ∃ c, CloneAt body i method (u.regs 10) (keyHashCode h signature.data) t c := by
  obtain ⟨c, call⟩ := exit.clone cut entry
  have tx := call.bodyAtOfLayout exit cut entry selected script layout
  have base := layout.digest
  have keep := call.kept exit cut
  have stack := (DigestLayout.setupIn base).2.after (entry.kept.trans keep)
  refine ⟨c, call, tx, call.slots exit cut entry, ?_, ?_, ?_, entry.helpers.clone.after keep,
    stack, entry.code.after keep, ?_⟩
  · intro k hk
    exact (call.frame.byte (by
      rw [entry.extent.1]
      have bound := exit.view.size.2
      split <;> exact separate (by decide)
        ((Nat.add_le_add_left bound _).trans (by decide)) (.inl (by decide))) hk).trans
        (exit.view.contents k hk)
  · exact (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans exit.view.guard
  · exact (call.frame _ _ (separate (by decide) (by decide) (by decide))).trans exit.view.disabled
  refine ⟨?_, tx.limits⟩
  intro x hx
  change x.toNat < 0x4100000
  simp only [permissions] at hx
  omega

/-- The retained header, slots and executable images all refer to the
same checked call on the original transaction. -/
theorem StripReturned.enterClone (exit : StripReturned (u.regs 10)
    (keyHashCode h signature.data) v t) (cut : SigningCut u v 116)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ c, CloneAt body i method (u.regs 10) (keyHashCode h signature.data) t c := by
  exact StripReturned.enterCloneOfLayout exit cut entry selected script
    (.fixture entry.tx unlock size input)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
