import BtcLean.Impl.ISA.Spend.LongScript
import BtcLean.Impl.ISA.X86.EnginePushRejected
import BtcLean.Impl.ISA.X86.EngineScriptCaller

/-!
  # btcd refuses every spend with a bad script on x86-64

  NewEngine looks at the size and at the pushes of both scripts before it creates the stacks. The
  Script rule finds the same faults later, when it runs the scripts.

  Checked claims:
  * If a script has more than 10,000 bytes or an incomplete push, then NewEngine returns no
    engine and an error.
  * The full Script check refuses the spend as well.
  * This holds for all consensus flags and for every form of the output, with any witness.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (isPayToScriptHash isPushOnly scriptCheck)

/-- What the linked program and the runtime provide for the errors of NewEngine about the two
scripts. The set `protect` has the bytes that the runtime keeps while it builds an error. -/
structure ScriptErrors (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags) (old fs : Word)
    (script cap : Word) (sig : List UInt8) : Prop where
  /-- The runtime function that copies an error. -/
  box : Loaded live old m btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
  /-- The table of the error type. -/
  table : Loaded live old m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
  /-- The runtime can copy an error after the first two allocations. -/
  copies : LongRuntime p live respond old fs r f m
  /-- The functions that build the error for an incomplete push. -/
  parser : ErrorImage p live protect m old
  /-- The runtime answers their requests. -/
  parsing : ErrorResponses p live protect respond old fs r f m
  /-- The functions that build the error for an input script with other opcodes than pushes. -/
  scanner : PushErrorImage p live protect m old
  /-- The runtime answers their requests. -/
  scanning : PushResponses p live protect respond old fs m r f script cap sig

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {m : Memory} {r : Nat → Word} {f : Flags} {old fs : Word} {i : Nat} {flags : Script.Flags}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- If one of the scripts is not good, then NewEngine refuses the spend, and so does the Script
rule. For a P2SH output NewEngine can refuse the input script because of another opcode than a
push. -/
theorem ScriptCaller.refuses
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
      input.scriptSig.code.val.length}
    (h : ScriptCaller p live respond m r f old fs (pk := coin.output.scriptPubKey.code.val) at_
      flags)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap
      input.scriptSig.code.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬(Good input.scriptSig.code.val ∧ Good coin.output.scriptPubKey.code.val)) :
    RejectedPush p live respond old fs m r f at_.script at_.cap input.scriptSig.code.val
        (scriptCheck flags coins i tx) ∨
      RejectedScript p live protect respond old fs r f m (scriptCheck flags coins i tx) := by
  obtain ⟨clean, push, p2sh⟩ := h.bits
  have verdict : scriptCheck flags coins i tx = false := by
    by_cases long : 10000 < input.scriptSig.code.val.length ∨
        10000 < coin.output.scriptPubKey.code.val.length
    · exact Spend.scriptCheck_long flags ordered selected spent long
    refine Spend.scriptCheck_parseFailure flags ordered selected spent ?_
    by_contra parses
    simp only [not_or, not_not, not_lt] at long parses
    exact bad ⟨⟨long.1, parses.1⟩, long.2, parses.2⟩
  have starts (start : Starts p live respond old fs r f m at_.script
      (word input.scriptSig.code.val.length) at_.cap) :
      RejectedScript p live protect respond old fs r f m (scriptCheck flags coins i tx) := by
    rw [verdict]
    exact start.refuse h.setup h.parser errors.box errors.table errors.copies errors.parser
      errors.parsing h.free h.array h.unlocking h.locking h.size h.top h.link bad
  by_cases hash : flags.p2sh = true ∧ isPayToScriptHash coin.output.scriptPubKey.code.val = true
  · obtain ⟨on, lock⟩ := hash
    cases only : isPushOnly input.scriptSig.code.val with
    | false =>
      exact .inl (returns_notPushOnly ordered selected spent on h.setup at_ clean push
        (p2sh.trans on) h.top h.zero.1 h.zero.2 h.link h.objects.1 h.free h.parser h.scanner
        (h.unlocking.scanned h.parser h.scanner h.free)
        (h.locking.parsed (Spend.parses_of_scriptHash lock)) h.size lock only errors.scanner
        errors.scanning)
    | true =>
      exact .inr (starts (starts_hash h.setup at_ clean push (p2sh.trans on) h.top h.zero.1
        h.zero.2 h.objects h.engine h.free h.parser h.scanner h.unlocking h.locking h.size lock
        only))
  refine .inr (starts (starts_unlessHash h.setup at_ ?_ clean push ?_ h.top h.zero.1 h.zero.2
    h.objects h.parser h.unlocking h.locking h.size))
  · have small₁ := h.unlocking.small
    have small₂ := h.locking.small
    rw [h.size]
    have nil {l : List UInt8} (small : l.length < 2 ^ 31) (zero : word l.length = 0) : l = [] := by
      have := congrArg BitVec.toNat zero
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact List.length_eq_zero_iff.mp this
    by_contra both
    simp only [not_or, not_not] at both
    have empty : Good [] := ⟨by decide, Spend.parses_nil⟩
    rw [nil small₁ both.1, nil small₂ both.2] at bad
    exact bad ⟨empty, empty⟩
  · by_contra both
    simp only [not_or, Bool.not_eq_false] at both
    exact hash ⟨p2sh.symm.trans both.1, both.2⟩

end BtcLean.Impl.ISA.X86.NewEngine
