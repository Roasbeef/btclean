import BtcLean.Impl.ISA.RV64.EngineRuns

/-!
  # The verdict of btcd on every spend with complete scripts on RV64

  NewEngine either refuses a spend, or it returns an engine for Execute. This file joins the
  theorems on both outcomes.

  Checked claims of `EngineCaller.decides`: for all pairs of scripts that parse and that are not
  both empty, for every witness and for all consensus flags, one of three things happens:
  * NewEngine refuses the spend by the witness rule, and so does the Script rule.
  * NewEngine refuses a P2SH input that is not push-only, and so does the Script rule.
  * NewEngine returns an engine, and Execute accepts it exactly if the Script rule accepts
    the spend.

  The caller can give a source of the spent outputs. For Taproot spends it must do so, because
  their signature hash covers all spent outputs.

  `EngineCaller.splits` has the same claims for spends that run no witness program. It has no
  premise about the hashes of the transaction, because btcd does not use them there.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.BuildWitness (Refusal)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big below call most more : Nat} {m : Memory}
  {r : Nat → Word} {old wit n rows row method out : Word} {sig pk : List UInt8} {lib : Library}
  {flags : Script.Flags} {P : Prop}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- btcd agrees with the full Script check for all spends with complete scripts, apart from
spends with two empty scripts and from spends that run a witness program. For the last ones the
premises `native` and `nested` say what holds. -/
theorem EngineCaller.splits
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ [])
    (native : flags.witness = true → sig = [] → ∀ ver program,
      witnessProgram? pk = some (ver, program) → P)
    (nested : flags.witness = true → isPayToScriptHash pk = true → witnessProgram? pk = none →
      sig = pushEncoding (FinalToken.last sig).data → ∀ ver program,
        witnessProgram? (FinalToken.last sig).data = some (ver, program) → P) :
    (∃ k, Refuses k p live respond old r m (scriptCheck flags coins i tx)) ∨
      RejectedPush p live respond old m r at_.script at_.cap sig (scriptCheck flags coins i tx) ∨
        Runs p lib live respond rest m r old at_.script (word sig.length) at_.cap
          (scriptCheck flags coins i tx) ∨ P := by
  have calm : ∀ s, rest s s := fun s => T.weaker s s (.inl rfl)
  have budget : 10521 * fee + H.charge 96 + 16 * H.charge 24 + big ≤ spare := by
    unfold witnessBudget at rich
    omega
  have full : sig ≠ [] ∨ pk ≠ [] := by
    by_cases nil : sig = []
    · exact .inr (some' nil)
    · exact .inl nil
  -- A P2SH input that is not push-only.
  by_cases bad : (flags.p2sh && isPayToScriptHash pk) = true ∧ isPushOnly sig = false
  · obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp bad.1
    exact .inr (.inl (h.refuses T.error T.responses ordered selected spent left.symm right.symm
      bad.2 lock on))
  have push : (flags.p2sh && isPayToScriptHash pk) = true → isPushOnly sig = true := fun both =>
    by_contra fun no => bad ⟨both, Bool.eq_false_iff.mpr no⟩
  cases on : flags.witness with
  | false =>
    obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns calm full push fun yes =>
      absurd (on.symm.trans yes) (by decide)
    exact .inr (.inr (.inl ⟨_, _, vm, pair, main, alt, s, ret, fun _ => h.judges G stack A.copy
      (by omega) ordered selected spent left right some' push (.inl on) ret⟩))
  | true =>
  have both := (h.witness on).1
  have hash (lock : isPayToScriptHash pk = true) : isPushOnly sig = true := push (by
    rw [both, lock]
    rfl)
  -- A spend that the witness rule refuses.
  cases reason : refusal sig pk (tx.inputWitness i) with
  | some k =>
    refine .inl ⟨k, h.refuses_witness reason on full hash T.refusal T.box (fun wrapped =>
      ⟨T.native, T.push, fun j _ _ => T.answers _ _ ?_⟩) ordered selected spent left right⟩
    subst wrapped
    unfold refusal at reason
    split at reason
    · split at reason <;> cases reason
    split at reason
    · next both' =>
      obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp both'.2
      exact (FinalToken.nested_shape found).1.2
    · split at reason <;> cases reason
  | none =>
  refine .inr (.inr ?_)
  unfold refusal at reason
  split at reason
  · next found =>
    -- A native witness program.
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next none' =>
      exact .inr (native on none' ver program found)
    · cases reason
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both' =>
    -- A witness program inside P2SH.
    obtain ⟨lock, found⟩ := both'
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next only =>
      exact .inr (nested on lock plain only ver program found)
    · cases reason
  next none' =>
  -- No witness and no witness program.
  split at reason
  · next empty =>
    have absent (lock : isPayToScriptHash pk = true) :
        witnessProgram? (FinalToken.last sig).data = none :=
      Option.not_isSome_iff_eq_none.mp fun found => none' ⟨lock, found⟩
    obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns calm full push fun _ =>
      ⟨plain, empty, absent⟩
    exact .inl ⟨_, _, vm, pair, main, alt, s, ret, fun _ => h.judges G stack A.copy (by omega)
      ordered selected spent left right some' push (.inr ⟨empty, plain, fun lock redeem tail ok =>
        (redeem_program h.short.1 (hash lock) ok).trans (absent lock)⟩) ret⟩
  · cases reason

/-- btcd agrees with the full Script check for all spends with complete scripts, apart from
spends with two empty scripts. -/
theorem EngineCaller.decides
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : ¬Taproots flags pk → 1001 < items.length → ∃ d rate,
      LongSupplies p lib H need d rate items.length ∧
        witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (C : HashCaller p I m r flags sig pk tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ [])
    (F : Supplied p live respond rest old m r n rows row method out)
    (tap : Taproots flags pk → r 9 ≠ 0 ∧ TaprootCaller p lib live I respond H a
      (10000 * fee + spare) m r old at_.script (word sig.length) at_.cap n row method
        out ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare below call most
        more ∧ TaprootLong p lib H items fee need big spare call more) :
    (∃ k, Refuses k p live respond old r m (scriptCheck flags coins i tx)) ∨
      RejectedPush p live respond old m r at_.script at_.cap sig (scriptCheck flags coins i tx) ∨
        Runs p lib live respond rest m r old at_.script (word sig.length) at_.cap
          (scriptCheck flags coins i tx) := by
  have tap (on : Taproots flags pk) :=
    let ⟨some', K, long⟩ := tap on
    (⟨some', _, _, _, _, K, long⟩ : r 9 ≠ 0 ∧ ∃ e call most more, TaprootCaller p lib live I respond
      H a (10000 * fee + spare) m r old at_.script (word sig.length) at_.cap n row method out
      ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare e call most more ∧
        TaprootLong p lib H items fee need big spare call more)
  rcases h.splits T G A stack rich ordered selected spent left right some' (P := Runs p lib live
      respond rest m r old at_.script (word sig.length) at_.cap (scriptCheck flags coins i tx))
    (fun on none' _ _ found => h.native_runs T G A many C stack rich ordered selected spent left
      right F tap none' on found)
    fun on lock plain only _ _ found => h.nested_runs T G A
      (many fun ⟨_, _, _, one, _⟩ => nomatch plain.symm.trans one) C stack rich ordered selected
      spent left right F only lock found on with
    out | out | out | out
  · exact .inl out
  · exact .inr (.inl out)
  · exact .inr (.inr out)
  · exact .inr (.inr out)

end BtcLean.Impl.ISA.RV64.NewEngine
