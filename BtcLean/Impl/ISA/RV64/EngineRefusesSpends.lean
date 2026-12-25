import BtcLean.Impl.ISA.RV64.EngineNestedCalled
import BtcLean.Impl.ISA.RV64.EngineRefuses
import BtcLean.Impl.ISA.RV64.EngineReturns
import BtcLean.Impl.ISA.Spend.WitnessRefusals

/-!
  # btcd and the Script rule refuse the same spends by their witness on RV64

  Checked claims:
  * `refusal` tells from the two scripts and the witness whether the witness rule refuses
    a spend before any script runs, and why.
  * In each such case NewEngine returns no engine and btcd's error for this reason, and
    the Script rule refuses the spend.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.BuildWitness (Refusal)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- Why the witness rule refuses a spend before any script runs, if it does. -/
def refusal (sig pk : List UInt8) (witness : List (List UInt8)) : Option Refusal :=
  if (witnessProgram? pk).isSome then
    if sig = [] then none else some .malleated
  else if isPayToScriptHash pk ∧ (witnessProgram? (FinalToken.last sig).data).isSome then
    if sig = pushEncoding (FinalToken.last sig).data then none else some .wrapped
  else if witness = [] then none else some .unexpected

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count : Nat} {m : Memory} {r : Nat → Word} {old : Word} {sig pk : List UInt8}
  {flags : Script.Flags} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {k : Refusal}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The Script rule refuses every spend that has a reason. For a P2SH output with an input
script that is not push-only, `EngineCaller.refuses` gives an earlier error. -/
theorem refusal_verdict (reason : refusal sig pk (tx.inputWitness i) = some k)
    (active : flags.witness = true) (both : flags.p2sh = true) (short : sig.length ≤ 10000)
    (pushes : isPayToScriptHash pk = true → isPushOnly sig = true)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val) :
    scriptCheck flags coins i tx = false := by
  subst left right
  rw [scriptCheck_eq flags ordered selected spent]
  unfold refusal at reason
  split at reason
  · next found =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · cases reason
    · next given => exact Spend.refuses_malleated active found given
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both' =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp both'.2
    split at reason
    · cases reason
    next wrong =>
    refine Spend.refuses_wrapped active both both'.1 plain short (pushes both'.1) found ?_
    intro redeem found' eq
    have last := (FinalToken.nested_shape found').2.2.2.2
    rw [← eq] at last
    exact wrong (last.symm ▸ eq)
  · next none' =>
    split at reason
    · cases reason
    next given =>
    refine Spend.refuses_unexpected active plain short given fun lock _ => ?_
    exact Option.not_isSome_iff_eq_none.mp fun found => none' ⟨lock, found⟩

/-- When the witness rule has a reason to refuse a spend, NewEngine returns btcd's error for
it and no engine, and the Script rule refuses the spend. -/
theorem EngineCaller.refuses_witness
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (reason : refusal sig pk (tx.inputWitness i) = some k) (active : flags.witness = true)
    (some' : sig ≠ [] ∨ pk ≠ []) (hash : isPayToScriptHash pk = true → isPushOnly sig = true)
    (helper : BuildWitness.Image p live m old) (box : RefusalRuntime p live respond old r m)
    (more : k = .wrapped → BuildWitness.NativeImage p live m old ∧ PushCode p live m old ∧
      ∀ j, j + (FinalToken.last sig).data.length ≤ sig.length →
        (FinalToken.last sig).data = (sig.drop j).take (FinalToken.last sig).data.length →
        PushRuntime p live respond old r m (at_.script + word j)
          (FinalToken.last sig).data.length)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val) :
    Refuses k p live respond old r m (scriptCheck flags coins i tx) := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, -⟩ := h.witness active
  rw [refusal_verdict reason active both h.short.1 hash ordered selected spent left right]
  have on' : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ (0 : Word) := fun none =>
    absurd ((on.mp none).symm.trans active) (by decide)
  have set : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ (0 : Word) := fun none =>
    absurd ((p2sh.mp none).symm.trans both) (by decide)
  unfold refusal at reason
  split at reason
  · next found =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · cases reason
    next given =>
    cases reason
    exact NewEngine.refuses_native h.setup at_ observed clean push minimal on' set
      (Bool.eq_false_iff.mpr fun lock => by
        rw [scriptHash_plain lock] at found
        cases found) found given h.top h.guard h.room_ h.objects h.apart h.free h.parser h.unlocking
      h.locking h.size h.short.1 h.stack h.allocations helper box h.link
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both' =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp both'.2
    split at reason
    · cases reason
    next wrong =>
    cases reason
    obtain ⟨native, extra, answers⟩ := more rfl
    obtain ⟨deep, take⟩ := h.wrapped active both'.1
    exact NewEngine.refuses_nested h.setup at_ observed clean push minimal on' set h.top h.objects
      h.engine h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size both'.1 h.short.1
      (hash both'.1) plain found (by rw [← (FinalToken.nested_shape found).2.1]; exact wrong)
      h.stack h.allocations helper native take extra answers box h.link
  next none' =>
  split at reason
  · cases reason
  next given =>
  cases reason
  have present := List.length_pos_iff.mpr given
  by_cases lock : isPayToScriptHash pk = true
  · obtain ⟨deep, take⟩ := h.wrapped active lock
    have absent := Option.not_isSome_iff_eq_none.mp fun found => none' ⟨lock, found⟩
    exact NewEngine.refuses_redeem h.setup at_ observed present clean push minimal on' set h.top
      h.objects h.engine h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock
      h.short.1 (hash lock) plain absent h.stack h.allocations helper take box h.link
  · have wide {bytes : List UInt8} (few : bytes.length ≤ 10000) (some' : bytes ≠ []) :
        word bytes.length ≠ 0 := fun zero => some' ((EngineCaller.word_nil few).mp zero)
    exact (NewEngine.returns_unexpected h.setup at_
      (some'.imp (wide h.short.1) fun given => by rw [h.size]; exact wide h.short.2 given)
      clean push (Bool.eq_false_iff.mpr lock) plain h.top h.guard h.room_ h.objects h.apart h.free
      h.parser h.unlocking h.locking h.size h.short.1 h.short.2 h.stack h.allocations minimal on'
      set observed present helper (fun vm pair main alt s path _ =>
        box vm pair main alt s s path (.inl rfl)) h.link).refuses

end BtcLean.Impl.ISA.RV64.NewEngine
