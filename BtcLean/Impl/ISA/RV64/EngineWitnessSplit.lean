import BtcLean.Impl.ISA.RV64.EngineWitnessSplitSetup
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroRun
import BtcLean.Impl.ISA.RV64.ExecuteSplitSpend

/-!
  # The RV64 constructor and Execute for one push in each script

  The selected scriptSig and the locking script are distinct
  slices. The modeled runtime supplies the four allocations,
  both alternate-stack conversions and the optional false-top
  conversion. The same engine is used throughout.

  Checked claims:
  * All linked entry and runtime conditions hold for the given layout.
  * With zero machine flags, the checked return agrees with
    the independent selected-input Script check when witness
    checking is disabled or the selected witness is empty.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Split

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {first second : Script.Token}

/-- The first conversion protects the script pair and the inherited
slot. The second protects both slots. A false top item has a further
conversion response available at the reached error call. -/
theorem callsAt {m : Memory} {r : Nat → Word} {script len cap : Word} :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt
      r m script len cap s →
      DisjointRead (dispatchBase old) 136 pair 48 ∧ DispatchStack permissions live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      SplitPushCalls permissions live respond m old vm pair main 0x5000 (r 27)
        (invoke s 0x5000) := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨separate (by decide) (by decide) (by decide), numberStack.caller,
    separate (by decide) (by decide) (by decide), prior 5, dropLive, priorSpan (by decide),
    conversion _, fun u _ _ _ _ => ⟨prior 5, dropLive, priorSpan (by decide), conversion u,
      fun _ t _ _ _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩⟩

/-- The two-script caller has all the reached conversion responses. -/
theorem calls :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt
      (regs i pk) (memory i count sig pk) 0xc000 (word sig.length) (word sig.length) s →
      DisjointRead (dispatchBase old) 136 pair 48 ∧ DispatchStack permissions live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      SplitPushCalls permissions live respond (memory i count sig pk) old vm pair main 0x5000
        (regs i pk 27) (invoke s 0x5000) :=
  callsAt

/-- Every selected input in the reserved pointer array supplies a
checked caller for the two complete pushes in separate scripts. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21) (unlock : PushSequence sig [first])
    (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    SplitPushEntry permissions live respond (memory i count sig pk) (regs i pk) old 0x5000
      (entry (ordered valid fit sigSmall pkSmall) valid fit) sig pk := by
  have ok := ordered valid fit sigSmall pkSmall
  refine ⟨rfl, setup ok, rfl, rfl, objects, apart, stackClear, image ok,
    unlocking ok valid fit unlock sigSmall, locking ok lock pkSmall, rfl,
    stackSetup ok, stackAllocations,
    transaction, show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide, ?_,
    reload ok 16 rfl (text 24 rfl (by decide +kernel)),
    reload ok 22 rfl (text 30 rfl (by decide +kernel)), readable (by decide), ?_, ?_,
    by decide, calls⟩
  · exact ⟨reload ok 19 rfl (text 27 rfl (by decide +kernel)),
      reload ok 20 rfl (text 28 rfl (by decide +kernel)),
      reload ok 18 rfl (text 26 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 27 rfl (text 35 rfl (by decide +kernel)),
      reload ok 14 rfl (text 22 rfl (by decide +kernel)),
      reload ok 10 rfl (text 18 rfl (by decide +kernel)),
      reload ok 35 rfl (descriptor 43 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 17 rfl (text 25 rfl (by decide +kernel)),
      reload ok 25 rfl (text 33 rfl (by decide +kernel)),
      reload ok 26 rfl (text 34 rfl (by decide +kernel))⟩

/-- The zero-flag RV64 caller returns the selected scriptCheck result
for these pushes when the specification has witness checking off or
the selected witness is empty. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig) (locking : coin.output.scriptPubKey.code.val = pk)
    (unlock : PushSequence sig [first]) (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    SplitPushRun permissions live respond (memory i tx.body.inputs.val.length sig pk)
      (regs i pk) old 0xc000 (word sig.length) (word sig.length) 0x5000
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_splitPush flags ordered selected spent unlocking locking unlock lock
    sigSmall pkSmall allowed (entry (Split.ordered valid fit sigSmall pkSmall) valid fit)
    (machine valid fit unlock lock sigSmall pkSmall)

end BtcLean.Impl.ISA.RV64.EngineWitness.Split
