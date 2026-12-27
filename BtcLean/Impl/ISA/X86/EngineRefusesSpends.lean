import BtcLean.Impl.ISA.Spend.WitnessRefusals
import BtcLean.Impl.ISA.X86.EngineCaller
import BtcLean.Impl.ISA.X86.EngineNestedCalled
import BtcLean.Impl.ISA.X86.EngineRefuses
import BtcLean.Impl.ISA.X86.EngineRefusesNested

/-!
  # btcd and the Script rule refuse the same spends by their witness on x86-64

  Checked claims:
  * `refusal` tells from the two scripts and the witness whether the witness rule refuses
    a spend before any script runs, and why.
  * In each such case NewEngine returns no engine and btcd's error for this reason, and
    the Script rule refuses the spend.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (Refusal)
open BtcLean.Script
open BtcLean.Serialize

/-- Why the witness rule refuses a spend before any script runs, if it does. -/
def refusal (sig pk : List UInt8) (witness : List (List UInt8)) : Option Refusal :=
  if (witnessProgram? pk).isSome then
    if sig = [] then none else some .malleated
  else if isPayToScriptHash pk ∧ (witnessProgram? (FinalData.last sig).data).isSome then
    if sig = pushEncoding (FinalData.last sig).data then none else some .wrapped
  else if witness = [] then none else some .unexpected

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word}
  {i room : Nat} {sig pk : List UInt8} {flags : Script.Flags} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {k : Refusal}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
    sig.length} {sc : Word}

/-- The Script rule refuses every spend that has a reason. For a P2SH output with an input
script that is not push-only, `EngineCaller.refuses` gives an earlier error. -/
theorem refusal_verdict (reason : refusal sig pk (tx.inputWitness i) = some k)
    (active : flags.witness = true) (both : flags.p2sh = true) (short : sig.length ≤ 10000)
    (pushes : isPayToScriptHash pk = true → isPushOnly sig = true)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk) :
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
    have last : (FinalData.last input.scriptSig.code.val).data = redeem := by
      rw [eq, FinalData.last, (nested_shape found').2.2.1]
      rfl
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
    (h : EngineCaller p live I respond H a room m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (reason : refusal sig pk (tx.inputWitness i) = some k) (active : flags.witness = true)
    (some' : sig ≠ [] ∨ pk ≠ [])
    (hash : isPayToScriptHash pk = true →
      isPushOnly sig = true ∧ RedeemStack p live respond m r f old fs)
    (helpers : WitnessImage p live m old) (box : RefusalRuntime p live respond old fs r f m)
    (more : k = .wrapped → PushCode p live m old ∧
      ∀ j, j + (FinalData.last sig).data.length ≤ sig.length →
        (FinalData.last sig).data = (sig.drop j).take (FinalData.last sig).data.length →
        PushRuntime p live respond old fs r f m (at_.script + word j)
          (FinalData.last sig).data.length)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk) :
    Refuses k p live respond old fs r f m (scriptCheck flags coins i tx) := by
  obtain ⟨clean, push, minimal, on, p2sh⟩ := h.bits
  obtain ⟨both, observed, code⟩ := h.witness active
  rw [refusal_verdict reason active both h.short.1 (fun lock => (hash lock).1) ordered selected
    spent left right]
  have apart (vm pair : Word) (t : State) (path : ViaPair p live respond old fs vm pair r f m t) :
      ClearAt true old vm 440 ∧ ClearAt true old pair 48 := by
    have ⟨w, viaObject, _⟩ := path
    exact ⟨h.engine vm w viaObject, h.array vm pair t path⟩
  unfold refusal at reason
  split at reason
  · next found =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · cases reason
    next given =>
    cases reason
    exact NewEngine.refuses_native h.setup at_ observed clean push minimal (on.trans active)
      (p2sh.trans both) (program_ordinary found) found given h.top h.zero.1 h.zero.2 h.link.1
      h.objects apart h.free h.parser h.unlocking h.locking h.size h.short.1 h.stack h.allocations
      helpers box
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both' =>
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp both'.2
    split at reason
    · cases reason
    next wrong =>
    cases reason
    obtain ⟨extra, answers⟩ := more rfl
    obtain ⟨valid, deep⟩ := hash both'.1
    exact NewEngine.refuses_nested h.setup at_ observed clean push minimal (on.trans active)
      (p2sh.trans both) h.top h.zero.1 h.zero.2 h.link.1 h.objects h.engine h.array h.free deep
      h.parser h.scanner h.unlocking h.locking h.size both'.1 h.short.1 valid plain found
      (by rw [← (nested_shape found).2.1]; exact wrong) h.stack h.allocations code helpers extra
      answers box
  next none' =>
  split at reason
  · cases reason
  next given =>
  cases reason
  have present := List.length_pos_iff.mpr given
  by_cases lock : isPayToScriptHash pk = true
  · obtain ⟨valid, deep⟩ := hash lock
    have absent := Option.not_isSome_iff_eq_none.mp fun found => none' ⟨lock, found⟩
    exact NewEngine.refuses_redeem h.setup at_ observed present clean push minimal
      (on.trans active) (p2sh.trans both) h.top h.zero.1 h.zero.2 h.link.1 h.objects h.engine
      h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock h.short.1 valid plain
      absent h.stack h.allocations code helpers box
  · have wide {bytes : List UInt8} (few : bytes.length ≤ 10000) (some' : bytes ≠ []) :
        word bytes.length ≠ 0 := by
      intro zero
      have := congrArg BitVec.toNat zero
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact some' (List.eq_nil_of_length_eq_zero this)
    exact (NewEngine.returns_unexpected h.setup at_ observed present
      (some'.imp (wide h.short.1) fun given => by rw [h.size]; exact wide h.short.2 given)
      clean push minimal (on.trans active) (p2sh.trans both) (Bool.eq_false_iff.mpr lock) plain
      h.top h.zero.1 h.zero.2 h.link.1 h.objects apart h.free h.parser h.unlocking h.locking h.size
      h.short.1 h.short.2 h.stack h.allocations helpers fun vm pair main alt s path _ =>
        box vm pair main alt s s path (.inl rfl)).refuses

end BtcLean.Impl.ISA.X86.NewEngine
