import BtcLean.Impl.ISA.RV64.EngineWitnessDupMemory

/-!
  # A concrete RV64 entry for an unlocking push and OP_DUP

  All three conversion replies and four allocation replies come
  from the existing deterministic service. DupN reads the allocated
  main stack and needs no further service.

  Checked claims:
  * Every selected slot within the reserved input array supplies
    the constructor, parser and Execute premises.
  * The checked return agrees with the independent scriptCheck
    result for the zero-flag caller when no witness is unexpected.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig : List UInt8} {first : Script.Token}

/-- The nested helper frame avoids the engine, main array and write barrier. -/
theorem frame : DupFrame permissions (dispatchBase old) (window 0) (window 2) 1003 := by
  refine ⟨⟨by decide, readable (by decide)⟩, writable (by decide) (by decide),
    ?_, ?_, ?_, readable (by decide)⟩
  all_goals exact separate (by decide) (by decide) (by decide)

/-- One complete unlocking push and OP_DUP supply all the checked
caller and runtime premises for the concrete selected input. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21) (unlock : PushSequence sig [first])
    (small : sig.length ≤ 10000) :
    DupEntry permissions live respond (memory i count sig) (Split.regs i [118]) old 0x5000
      (entry (ordered valid fit small) valid fit) sig := by
  have ok := ordered valid fit small
  have parsed : Parses [118] := (parses_cons 118 []).mpr ⟨⟨118, []⟩, [], rfl, parses_nil⟩
  refine ⟨?_, helper ok, fun _ _ => outside (by decide) (by decide),
    by rw [guard ok]; decide, ?_⟩
  · refine ⟨rfl, (setup ok).1, rfl, rfl, objects, apart, stackClear, image ok,
      Split.parsed (data := 0xc000) (by decide) (by decide) (SplitFixture.unlocking ok)
        unlock.parses small,
      Split.parsed (data := 0x9000) (by decide) (by decide) (SplitFixture.locking ok)
        parsed (by decide), rfl, (setup ok).2, stackAllocations, transaction,
      show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide, ?_,
      reload ok 16 rfl (text 24 rfl (by decide +kernel)),
      reload ok 22 rfl (text 30 rfl (by decide +kernel)), readable (by decide), ?_, ?_,
      by decide, Split.callsAt⟩
    · exact ⟨reload ok 19 rfl (text 27 rfl (by decide +kernel)),
        reload ok 20 rfl (text 28 rfl (by decide +kernel)),
        reload ok 18 rfl (text 26 rfl (by decide +kernel))⟩
    · exact ⟨reload ok 27 rfl (text 35 rfl (by decide +kernel)),
        reload ok 14 rfl (text 22 rfl (by decide +kernel)),
        reload ok 10 rfl (text 18 rfl (by decide +kernel)),
        reload ok 36 rfl (descriptor 43 rfl (by decide +kernel))⟩
    exact ⟨reload ok 17 rfl (text 25 rfl (by decide +kernel)),
      reload ok 25 rfl (text 33 rfl (by decide +kernel)),
      reload ok 26 rfl (text 34 rfl (by decide +kernel))⟩
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact frame

/-- With one selected unlocking push and locking OP_DUP, the zero-flag
RV64 execution returns the independent verdict whenever witness
checking is disabled or the selected witness is empty. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = [118])
    (unlock : PushSequence sig [first]) (small : sig.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    SplitPushRun permissions live respond (memory i tx.body.inputs.val.length sig)
      (Split.regs i [118]) old 0xc000 (word sig.length) (word sig.length) 0x5000
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_dup flags ordered selected spent unlocking locking unlock small allowed
    (entry (Dup.ordered valid fit small) valid fit) (machine valid fit unlock small)

end BtcLean.Impl.ISA.RV64.EngineWitness.Dup
