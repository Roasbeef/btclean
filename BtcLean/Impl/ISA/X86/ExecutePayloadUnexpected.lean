import BtcLean.Impl.ISA.Spend.NumberSuffixUnexpected
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # A nonempty witness accompanying one x86-64 data push

  The constructor reads the actual witness length of the selected
  input. The locking script cannot match either template. With P2SH
  and WITNESS enabled, the witness helper reports error 63 before
  Execute. A false payload would also fail the Script Boolean test.

  Checked claims:
  * A nonempty selected witness causes the constructor to reject.
  * The verdict agrees with scriptCheck for either payload truth value.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs : Word} {respond : State → Option State} {f : Flags}

open BtcLean.Script in
/-- With an unexpected witness, the linked constructor returns the
copied error before Execute. The observed rejection agrees with
scriptCheck even when the payload itself casts to false. -/
theorem returns_payloadUnexpected (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (present : 0 < (tx.inputWitness i).length)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : UnexpectedEntry p live respond m r f old fs e (op :: tail)
      (tx.inputWitness i).length flags) :
    UnexpectedVerdict p live respond m r f old fs e.script e.cap
      (tx.inputWitness i).length (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, push, minimal, witness, p2sh, stack, low, high, canonical, runtime,
    apart, free, image, first, second, size, support, allocations, helpers, box⟩ := entry
  have small := Spend.payloadLength parse limit
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    simp only [List.length_cons] at small
    omega
  obtain ⟨ordinary, absent⟩ := Spend.pushNoTemplates parse pos
  refine ⟨returns_unexpected (sig := []) env e observed present (.inr nonzero) clean push minimal
    (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
    free image first second size (by decide) small support allocations helpers box, ?_⟩
  have nonempty : (tx.inputWitness i).isEmpty = false := by
    cases h : tx.inputWitness i with
    | nil => rw [h] at present; contradiction
    | cons => rfl
  intro t result execute
  obtain ⟨_, _, _, _, _, _, _, _, tab, _⟩ := result
  rw [tab, ite_eq_right (by decide),
    Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit]
  simp [on, nonempty]

end BtcLean.Impl.ISA.X86.Execute
