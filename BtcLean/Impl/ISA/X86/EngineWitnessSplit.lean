import BtcLean.Impl.ISA.X86.EngineWitnessSplitSetup
import BtcLean.Impl.ISA.X86.EngineWitnessZeroRun
import BtcLean.Impl.ISA.X86.ExecuteSplitSpend

/-!
  # The AMD64 btcd caller for one nonempty push in each script

  The selected scriptSig and locking script occupy distinct slices.
  The same responder supplies all four allocations, both alternate-stack
  error copies and the additional copy on a false result.

  Checked claims:
  * The installed images and caller fields discharge the linked
    constructor and Execute premises for both pushes.
  * With zero machine flags, the checked return agrees with scriptCheck
    when witness checking is disabled or the selected witness is empty.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- The first conversion protects the script headers and occupied slot.
The second protects the new top at depth two. The same responder handles
the optional final conversion after a false pop. -/
theorem callsAt {r : Nat → Word} {m : Memory} {script len cap : Word} :
    ∀ vm pair main alt s, Returned permissions live respond old 0 vm pair main alt
      r .unknown m script len cap s →
      DisjointRead main (24 * 1003) (child old) 440 ∧
      SplitPushCalls permissions live respond m old 0 vm pair main (r 5) 0x5000 (r 14)
        (invoke s 0x5000) := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  refine ⟨separate (by decide) (by decide) (by decide), prior 5,
    ⟨dropLive, priorSpan (by decide), priorSpan (by decide)⟩, conversion _, ?_⟩
  intro u _ _ _ _
  exact ⟨prior 5, ⟨dropLive.original, dropLive.link, dropLive.stack, dropLive.engine,
    priorSpan (by decide)⟩, conversion u, fun t _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

/-- The caller for two separate pushes supplies every reached conversion. -/
theorem calls :
    ∀ vm pair main alt s, Returned permissions live respond old 0 vm pair main alt
      (regs i pk) .unknown (memory i count sig pk) 0xc000 (word sig.length) (word sig.length) s →
      DisjointRead main (24 * 1003) (child old) 440 ∧
      SplitPushCalls permissions live respond (memory i count sig pk) old 0 vm pair main
        (regs i pk 5) 0x5000 (regs i pk 14) (invoke s 0x5000) :=
  callsAt

/-- The indexed caller satisfies all machine premises for two complete
pushes in separate scripts, including the linked return address. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    SplitPushEntry permissions live respond (memory i count sig pk) (regs i pk)
      .unknown old 0 0x5000 (entry valid fit sigSmall pkSmall) sig pk := by
  have ok := ordered valid fit sigSmall pkSmall
  have link : readLE (memory i count sig pk) (regs i pk 4) 8 = 0x5000 :=
    Segment.readField (i := 7) ok rfl
  refine ⟨rfl, setup ok, rfl, rfl, rfl, rfl, by rw [link]; decide,
    objects, clear, Push.free, parser ok, unlocking valid fit sigSmall pkSmall unlock,
    locking ok lock pkSmall, rfl, stackSetup ok, stackAllocations, transaction, ?_, ?_, ?_, ?_,
    by decide, calls⟩
  · exact ⟨reload ok 16 rfl (text 24 rfl (by decide +kernel)),
      reload ok 17 rfl (text 25 rfl (by decide +kernel)),
      reload ok 15 rfl (text 23 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 13 rfl (text 21 rfl (by decide +kernel)),
      reload ok 19 rfl (text 27 rfl (by decide +kernel)),
      reload ok 33 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩
  · exact ⟨reload ok 24 rfl (text 32 rfl (by decide +kernel)),
      reload ok 10 rfl (text 18 rfl (by decide +kernel)),
      reload ok 32 rfl (descriptor 40 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 14 rfl (text 22 rfl (by decide +kernel)),
      reload ok 22 rfl (text 30 rfl (by decide +kernel)),
      reload ok 23 rfl (text 31 rfl (by decide +kernel))⟩

/-- The zero-flag AMD64 caller returns the independent scriptCheck result
when witness checking is disabled or the selected witness is empty. -/
theorem agrees (flags : Script.Flags) {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig) (locking : coin.output.scriptPubKey.code.val = pk)
    (unlock : PushSequence sig [first]) (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    SplitPushRun permissions live respond (memory i tx.body.inputs.val.length sig pk)
      (regs i pk) .unknown old 0 0xc000 (word sig.length) (word sig.length) 0x5000
      (Script.scriptCheck flags coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact Execute.returns_splitPush flags ordered selected spent unlocking locking unlock lock
    sigSmall pkSmall allowed (entry valid fit sigSmall pkSmall)
    (machine valid fit unlock lock sigSmall pkSmall)

end BtcLean.Impl.ISA.X86.EngineWitness.Split
