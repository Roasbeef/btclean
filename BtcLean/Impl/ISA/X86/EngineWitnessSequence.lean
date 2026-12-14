import BtcLean.Impl.ISA.X86.EngineWitnessSequenceSetup
import BtcLean.Impl.ISA.X86.EngineWitnessZeroRun
import BtcLean.Impl.ISA.X86.ExecutePushSpend

/-!
  # An indexed AMD64 btcd execution for any bounded push sequence

  The caller selects the specified input from the transaction's array.
  All verification bits in this machine fixture are zero. Both verdicts
  use the same responder as the earlier two-push fixture. The DropN copy
  preserves the actual last occupied slot at every supported depth.

  Checked claims:
  * Every selected input and complete bounded push sequence supplies
    all linked constructor and Execute premises.
  * With an empty scriptSig and WITNESS off, the final nil test agrees
    with scriptCheck for that input and spent output.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.RV64.EngineWitness (window)

private theorem top {n : Nat} (depth : n ≤ 1003) :
    RV64.Span (prior 5) (StackPush.slot (window 2) (n - 1)) 24 :=
  (priorSpan (a := window 2) (n := 24 * 1003) (i := 5) (by decide)).field
    (24 * (n - 1)) 24 (by omega)

/-- The responder preserves the occupied top across DropN and handles
the next conversion if the actual Boolean pop returns false. -/
theorem calls {n : Nat} (depth : n ≤ 1003) :
    ∀ vm pair main alt s, Returned permissions live respond old 0 vm pair main alt
      (regs i bytes) .unknown (memory i count bytes) 0 0 0 s →
      DisjointRead main (24 * 1003) (child old) 440 ∧
      PushSequenceCalls permissions live respond (memory i count bytes) old 0 vm main
        (regs i bytes 5) 0x5000 (regs i bytes 14) (invoke s 0x5000) n := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨separate (by decide) (by decide) (by decide), prior 5,
    ⟨dropLive.original, dropLive.link, dropLive.stack, dropLive.engine, top depth⟩,
    conversion _, fun t _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

/-- The indexed fixture satisfies every premise of the checked constructor
and Execute path within the 1,003-slot allocation. The script limit is
checked separately by the linked interpreter. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length ≤ 1003) :
    PushSequenceEntry permissions live respond (memory i count bytes) (regs i bytes)
      .unknown old 0 0x5000 (entry valid fit small) bytes tokens.length := by
  have ok := ordered valid fit small
  have link : readLE (memory i count bytes) (regs i bytes 4) 8 = 0x5000 :=
    Segment.readField (i := 7) ok rfl
  have flags : regs i bytes 8 = 0 := rfl
  refine ⟨by rw [flags]; decide, setup ok, by rw [flags]; decide,
    by rw [flags]; decide, by rw [flags]; decide, rfl, rfl, rfl, by rw [link]; decide,
    objects, clear, Push.free, parser ok, unlocking valid fit small, locking ok seq small, rfl,
    stackSetup ok, stackAllocations, transaction, ?_, ?_, ?_, ?_, by decide,
    calls depth⟩
  · exact ⟨reload ok 15 rfl (text 24 rfl (by decide +kernel)),
      reload ok 16 rfl (text 25 rfl (by decide +kernel)),
      reload ok 14 rfl (text 23 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 12 rfl (text 21 rfl (by decide +kernel)),
      reload ok 18 rfl (text 27 rfl (by decide +kernel)),
      reload ok 32 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩
  · exact ⟨reload ok 23 rfl (text 32 rfl (by decide +kernel)),
      reload ok 9 rfl (text 18 rfl (by decide +kernel)),
      reload ok 31 rfl (descriptor 40 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 13 rfl (text 22 rfl (by decide +kernel)),
      reload ok 21 rfl (text 30 rfl (by decide +kernel)),
      reload ok 22 rfl (text 31 rfl (by decide +kernel))⟩

/-- With an empty scriptSig and a nonempty locking sequence, the unflagged
machine returns scriptCheck's verdict for any pure flags with WITNESS off. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (off : flags.witness = false) (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    PushSequenceRun permissions live respond (memory i tx.body.inputs.val.length bytes)
      (regs i bytes) .unknown old 0 0 0 0x5000 tokens.length
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_pushSequence flags ordered selected spent sig pk seq small depth
    nonempty (.inl off) (entry valid fit small)
    (machine valid fit seq small (depth.trans (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.Sequence
