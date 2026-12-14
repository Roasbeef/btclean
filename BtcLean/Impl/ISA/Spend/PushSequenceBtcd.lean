import BtcLean.Impl.ISA.RV64.ExecutePushAbsent
import BtcLean.Impl.ISA.RV64.ExecutePushUnexpected
import BtcLean.Impl.ISA.X86.ExecutePushAbsent
import BtcLean.Impl.ISA.X86.ExecutePushUnexpected

/-!
  # Both btcd verdicts for a sequence of data pushes

  The two entries select the same input index and represent the same
  empty scriptSig and locking bytes. Both machines disable CLEANSTACK,
  SIGPUSHONLY and MINIMALDATA. With WITNESS on, P2SH must also be on
  and each constructor reads the selected witness count.

  Each runtime supplies the constructor allocations and the error
  copies reached on its path. A successful constructor passes its
  engine to Execute, which converts the DropN error and boxes
  ErrEvalFalse only for a false top. An unexpected witness instead
  causes the constructor to return its own copied error.

  Checked claims:
  * A nonempty sequence ends in a push of 1 to 520 bytes. Its
    Script Boolean cast is the value tested by the evaluator.
  * Within the script and stack limits both linked verdicts agree
    with scriptCheck, including negative zero and unexpected witnesses.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Impl.Btcd
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)

/-- Every complete nonempty push sequence has a last token whose
bounded payload determines the top item's Script truth value. -/
theorem PushSequence.last {bytes : List UInt8} {tokens : List Token}
    (seq : PushSequence bytes tokens) (nonempty : 0 < bytes.length) :
    ∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧
      token.data.length ≤ 520 ∧ pushTruth tokens = castToBool token.data := by
  have ne := mt seq.nil_iff.mpr (List.ne_nil_of_length_pos nonempty)
  obtain ⟨prior, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize tokens.getLast ne = token at eq
  subst tokens
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  exact ⟨token, by simp, pos, bound, by simp [pushTruth]⟩

/-- With an empty unlocking script and a nonempty locking sequence
of at most 1,000 nonempty pushes in 10,000 bytes, both btcd machines
return the verdict of scriptCheck. An unexpected witness makes both
constructors reject. Otherwise each returned engine executes the
sequence, pops its last payload and returns the result of its cast. -/
theorem agree_btcdPushSequence {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {bytes : List UInt8} {tokens : List Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (valid : flags.witness = true → flags.p2sh = true)
    {pr px : Permissions} {mr mx : Memory} {gr gx : Nat → Word}
    {fg : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {keepR keepX : Word → Prop}
    {runR : RiscV.State → Option RiscV.State} {runX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          RV64.Execute.PushSequenceAbsentEntry pr keepR runR mr gr grsp grlink er
            bytes tokens.length flags
        else
          RV64.NewEngine.UnexpectedEntry pr keepR runR mr gr grsp er bytes
            (tx.inputWitness i).length flags
      else RV64.Execute.PushSequenceEntry pr keepR runR mr gr grsp grlink er bytes tokens.length)
    (goX : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          X86.Execute.PushSequenceAbsentEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
            bytes tokens.length flags
        else
          X86.NewEngine.UnexpectedEntry px keepX runX mx gx fg gxsp gxfs ex bytes
            (tx.inputWitness i).length flags
      else X86.Execute.PushSequenceEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
        bytes tokens.length) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧
      verdict = (pushTruth tokens && !(flags.witness && !(tx.inputWitness i).isEmpty)) ∧
      (∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧
        token.data.length ≤ 520 ∧ pushTruth tokens = castToBool token.data) ∧
      if flags.witness && !(tx.inputWitness i).isEmpty then
        RV64.NewEngine.UnexpectedVerdict pr keepR runR mr gr grsp verdict ∧
        X86.NewEngine.UnexpectedVerdict px keepX runX mx gx fg gxsp gxfs ex.script ex.cap
          (tx.inputWitness i).length verdict
      else
        RV64.Execute.PushSequenceRun pr keepR runR mr gr grsp er.script er.cap grlink
          tokens.length verdict ∧
        X86.Execute.PushSequenceRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink
          tokens.length verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth,
    seq.last nonempty, ?_⟩
  by_cases on : flags.witness = true
  · rw [ite_eq_left on] at goR goX
    by_cases empty : (tx.inputWitness i).isEmpty = true
    · rw [ite_eq_left empty] at goR goX
      rw [ite_eq_right (by simp [empty])]
      exact ⟨RV64.Execute.returns_pushSequenceAbsent flags ordered selected spent sig pk
        seq size depth nonempty on (valid on) empty er goR,
        X86.Execute.returns_pushSequenceAbsent flags ordered selected spent sig pk
          seq size depth nonempty on (valid on) empty ex goX⟩
    rw [ite_eq_right empty] at goR goX
    rw [ite_eq_left (by simp [on, empty])]
    have present : 0 < (tx.inputWitness i).length := by
      cases h : tx.inputWitness i <;> simp [h] at empty ⊢
    exact ⟨RV64.Execute.returns_pushSequenceUnexpected flags ordered selected spent sig pk
      seq size depth nonempty on (valid on) present er goR,
      X86.Execute.returns_pushSequenceUnexpected flags ordered selected spent sig pk
        seq size depth nonempty on (valid on) present ex goX⟩
  rw [ite_eq_right on] at goR goX
  have off : flags.witness = false := Bool.eq_false_iff.mpr on
  rw [ite_eq_right (by simp [off])]
  exact ⟨RV64.Execute.returns_pushSequence flags ordered selected spent sig pk
    seq size depth nonempty (.inl off) er goR,
    X86.Execute.returns_pushSequence flags ordered selected spent sig pk
      seq size depth nonempty (.inl off) ex goX⟩

end BtcLean.Impl.ISA.Spend
