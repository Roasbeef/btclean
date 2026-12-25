import BtcLean.Impl.ISA.RV64.EngineLater
import BtcLean.Impl.ISA.RV64.EngineNestedCalled
import BtcLean.Impl.ISA.RV64.EngineProgramCalled
import BtcLean.Impl.ISA.RV64.EngineRefusesPush
import BtcLean.Impl.ISA.RV64.EngineRefusesSpends

/-!
  # The verdict of btcd on every spend with complete scripts on RV64

  NewEngine either refuses a spend, or it returns an engine for Execute. This file joins the
  theorems on both outcomes.

  Checked claims: for all pairs of scripts that parse and that are not both empty, for every
  witness and for all consensus flags, one of three things happens:
  * NewEngine refuses the spend by the witness rule, and so does the Script rule.
  * NewEngine refuses a P2SH input that is not push-only, and so does the Script rule.
  * NewEngine returns an engine, and Execute accepts it exactly if the Script rule accepts
    the spend.

  The statement leaves out spends of version-one programs of 32 bytes with active Taproot.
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

/-- What NewEngine needs apart from the premises about its caller: the code and the runtime
calls for the errors and for a witness program inside P2SH. -/
structure EngineTools (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (rest : State → State → Prop) (m : Memory) (r : Nat → Word)
    (old script cap : Word) (sig : List UInt8) : Prop where
  /-- The functions that find a witness program. -/
  native : BuildWitness.NativeImage p live m old
  /-- The functions for the errors of the witness rule. -/
  refusal : BuildWitness.Image p live m old
  /-- The functions that build and compare the push of a redeem script. -/
  push : PushCode p live m old
  /-- The function that looks for the spent output. -/
  fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
    (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
  /-- The caller gives no source of spent outputs. -/
  fetcher : r 9 = 0
  /-- The output script does not start at the address zero. -/
  present : r 10 ≠ 0
  /-- The runtime answers the requests for the push of a redeem script. -/
  answers : ∀ src n, n ≤ 42 → PushRuntime p live respond old r m src n
  /-- The premises about the caller allow no answer or these answers. -/
  weaker : ∀ s t, Rest p respond old r s t → rest s t
  /-- The runtime copies the errors of the witness rule. -/
  box : RefusalRuntime p live respond old r m
  /-- The code and the data for the errors of the push-only test. -/
  error : PushErrorImage p live protect m old script sig.length
  /-- The runtime answers the calls for these errors. -/
  responses : PushResponses p live protect respond old m r script cap sig

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big : Nat} {m : Memory} {r : Nat → Word}
  {old wit : Word} {sig pk : List UInt8} {lib : Library} {flags : Script.Flags}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- NewEngine returns an engine and a nil error. After that Execute returns a nil error
exactly if `verdict` holds, for every return address. -/
def Runs (p : Permissions) (lib : Library) (live : Word → Prop) (respond : State → Option State)
    (rest : State → State → Prop) (m : Memory) (r : Nat → Word) (old script len cap : Word)
    (verdict : Bool) : Prop :=
  ∃ hash g vm pair main alt s,
    Built hash g rest p live respond old vm pair main alt r m script len cap s ∧
      ∀ ra, Served p lib (Judged r old ra verdict) (invoke s ra)

/-- btcd agrees with the full Script check for all spends with complete scripts, apart from
Taproot spends and from spends with two empty scripts. -/
theorem EngineCaller.decides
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
    (old' : flags.witness = true → ∀ program, witnessProgram? pk = some (1, program) →
      program.length = 32 → flags.taproot = false) :
    (∃ k, Refuses k p live respond old r m (scriptCheck flags coins i tx)) ∨
      RejectedPush p live respond old m r at_.script at_.cap sig (scriptCheck flags coins i tx) ∨
        Runs p lib live respond rest m r old at_.script (word sig.length) at_.cap
          (scriptCheck flags coins i tx) := by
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
    exact .inr (.inr ⟨_, _, vm, pair, main, alt, s, ret, fun _ => h.judges G stack A.copy
      (by omega) ordered selected spent left right some' push (.inl on) ret⟩)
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
    obtain ⟨⟨n, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next none' =>
      obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns_native calm none' on found T.native T.fetch
        T.present A.present T.fetcher
      refine ⟨_, _, vm, pair, main, alt, s, ret, ?_⟩
      by_cases zero : n = 0
      · subst zero
        exact fun _ => h.judges_native G A stack (by omega) ordered selected spent left right none'
          found on ret
      · exact fun _ => h.judges_later G A.verify stack (by unfold laterBudget; omega) ordered
          selected spent left right none' found
          ⟨zero, fun one size _ => old' on program (one ▸ found) size⟩ on ret
    · cases reason
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both' =>
    -- A witness program inside P2SH.
    obtain ⟨lock, found⟩ := both'
    obtain ⟨⟨n, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next only =>
      obtain ⟨vm, pair, main, alt, s, c, -, ret⟩ := h.returns_nested only lock found on T.push
        T.native T.fetch A.present T.fetcher (T.answers _ _ (FinalToken.nested_shape found).1.2)
        fun s t answers => T.weaker s t
          (.inr ⟨_, _, (FinalToken.nested_shape found).1.2, answers⟩)
      refine ⟨_, _, vm, pair, main, alt, s, ret, ?_⟩
      by_cases zero : n = 0
      · subst zero
        exact fun _ => h.judges_nested G A stack (by omega) ordered selected spent left right only
          lock found both on ret
      · exact fun _ => h.judges_later_nested G A.verify stack A.copy (by omega) ordered selected
          spent left right only lock found ⟨zero, fun _ _ => nofun⟩ both on ret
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
    exact ⟨_, _, vm, pair, main, alt, s, ret, fun _ => h.judges G stack A.copy (by omega) ordered
      selected spent left right some' push (.inr ⟨empty, plain, fun lock redeem tail ok =>
        (redeem_program h.short.1 (hash lock) ok).trans (absent lock)⟩) ret⟩
  · cases reason

end BtcLean.Impl.ISA.RV64.NewEngine
