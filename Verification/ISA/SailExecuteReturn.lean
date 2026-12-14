import SailExecuteReturnTail
import SailExecuteConstructor

/-!
  # The paired RV64 btcd Execute return for push sequences

  The paired constructor supplies Execute with its actual engine.
  Sail and the checked trace agree on the segments around the four
  Go allocation responses and one or two error conversions.
  The machine has WITNESS, CLEANSTACK, SIGPUSHONLY
  and MINIMALDATA off. The specification can also enable WITNESS for a
  selected input whose witness is empty.

  Checked claims:
  * A nonempty locking sequence of up to 1,000 nonempty pushes reaches
    the public Execute return through the paired final depth check.
  * The nil error test agrees with the selected input's scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

open NewEngine (Returned)

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old ra : Word} {respond : State → Option State}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

/-- The constructor and Execute share the same engine. The paired
push loop and its continuation share the final Step checkpoint. -/
def PairedExecute (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word) (bytes : List UInt8)
    (tokens : List Script.Token) (result : Bool) : Prop :=
  ∃ vm pair main alt s t,
    Returned p live respond old vm pair main alt r m script 0 cap s ∧
    PairedConstructor p live respond old vm pair main alt m r s ∧
    PairedPush p live m r old vm main ra bytes tokens s t ∧
    PairedTail p live respond m r old vm main ra tokens result t

/-- Sail retires the linked Execute instructions on both branches.
The public nil test equals the truth of the final pushed payload. -/
theorem paired_executeReturn (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (nonempty : 0 < bytes.length)
    (depth : tokens.length ≤ 1000)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (entry : Execute.PushSequenceEntry p live respond m r old ra e bytes tokens.length) :
    PairedExecute p live respond m r old e.script e.cap ra bytes tokens
      (Spend.pushTruth tokens) := by
  obtain ⟨vm, pair, main, alt, s, t, ret, constructed, path⟩ :=
    paired_constructorPushSequence ramOK seq size nonempty depth e entry
  exact ⟨vm, pair, main, alt, s, t, ret, constructed, path,
    path.finish ramOK seq size nonempty depth e entry ret⟩

open BtcLean.Script in
/-- Under ordinary data permissions, the paired Execute verdict on
the selected input agrees with the independent script check. -/
theorem paired_executeSpend (ramOK : UserRAM p) (flags : BtcLean.Script.Flags)
    {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : Execute.PushSequenceEntry p live respond m r old ra e bytes tokens.length) :
    PairedExecute p live respond m r old e.script e.cap ra bytes tokens
      (scriptCheck flags coins i tx) := by
  have verdict : scriptCheck flags coins i tx = Spend.pushTruth tokens := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  exact paired_executeReturn ramOK seq size nonempty depth e entry

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_executeReturn
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_executeSpend

end BtcLean.Impl.ISA.RV64.SailCheck
