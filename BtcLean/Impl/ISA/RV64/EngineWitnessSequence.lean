import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceSetup
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroRun
import BtcLean.Impl.ISA.RV64.ExecutePushSpend

/-!
  # The RV64 constructor and Execute for arbitrary locking pushes

  The caller supplies the locking bytes and a nil scriptSig at
  the selected input. The original responder supplies the engine,
  pair, two stacks and the error conversions. Its protected
  interval covers the full 1,003-slot allocation.

  Checked claims:
  * All linked entry and runtime conditions hold for the given layout.
  * For one to 1,000 nonempty pushes, the public return agrees with
    the independent selected-input Script check with witness off.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- The responder preserves every occupied main-stack header across
the DropN conversion and answers a subsequent false-top conversion. -/
theorem calls {n : Nat} (depth : n ≤ 1003) :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt
      (regs i bytes) (memory i count bytes) 0 0 0 s →
      DispatchStack permissions live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      PushSequenceCalls permissions live respond (memory i count bytes) old vm main 0x5000
        (regs i bytes 27) (invoke s 0x5000) n := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have room : (window 2).toNat + 24 * n ≤ (window 5).toNat :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 24 depth) _).trans (by decide)
  exact ⟨numberStack.caller, separate (by decide) (by decide) (by decide), prior 5,
    dropLive, priorSpan room, conversion _,
    fun _ t _ _ _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

/-- Every selected input in the reserved pointer array supplies a
constructor and execution entry for the given push sequence. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length ≤ 1003) :
    PushSequenceEntry permissions live respond (memory i count bytes) (regs i bytes) old
      0x5000 (entry (ordered valid fit small) valid fit) bytes tokens.length := by
  have ok := ordered valid fit small
  refine ⟨setup ok, ?_, ?_, ?_, ?_, rfl, objects, apart, stackClear, image ok,
    unlocking ok valid fit, locking ok seq small, rfl, stackSetup ok, stackAllocations,
    transaction, show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide, ?_,
    reload ok 15 rfl (text 24 rfl (by decide +kernel)),
    reload ok 21 rfl (text 30 rfl (by decide +kernel)), readable (by decide), ?_, ?_,
    by decide, calls depth⟩
  all_goals try (rw [show regs i bytes 15 = 0 from rfl]; decide)
  · exact ⟨reload ok 18 rfl (text 27 rfl (by decide +kernel)),
      reload ok 19 rfl (text 28 rfl (by decide +kernel)),
      reload ok 17 rfl (text 26 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 26 rfl (text 35 rfl (by decide +kernel)),
      reload ok 13 rfl (text 22 rfl (by decide +kernel)),
      reload ok 9 rfl (text 18 rfl (by decide +kernel)),
      reload ok 34 rfl (descriptor 43 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 16 rfl (text 25 rfl (by decide +kernel)),
      reload ok 24 rfl (text 33 rfl (by decide +kernel)),
      reload ok 25 rfl (text 34 rfl (by decide +kernel))⟩

/-- With an empty scriptSig and witness off, the selected input's
locking sequence returns the independent scriptCheck verdict. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (off : flags.witness = false) (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    PushSequenceRun permissions live respond (memory i tx.body.inputs.val.length bytes)
      (regs i bytes) old 0 0 0x5000 tokens.length (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_pushSequence flags ordered selected spent sig pk seq small depth
    nonempty (.inl off) (entry (Sequence.ordered valid fit small) valid fit)
    (machine valid fit seq small (depth.trans (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.Sequence
