import BtcLean.Impl.ISA.Spend.Payload
import BtcLean.Impl.ISA.Spend.NumberSuffixUnexpected

/-!
  # RV64 payload rejection for an unexpected witness

  The selected input has an empty scriptSig and a nonempty witness.
  A locking script consisting of one nonempty data push matches
  neither P2SH nor the native witness program recognizer. The
  constructor returns its unexpected-witness error before Execute.

  Checked claims:
  * With both checks enabled the selected witness count is positive
    and the linked constructor rejects regardless of the payload.
  * The verdict agrees with scriptCheck for every possible Execute
    continuation since the constructor returns an error interface.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

open BtcLean.Script in
/-- With WITNESS and P2SH enabled and a nonempty selected witness,
the RV64 constructor rejects a single nonempty locking push and
empty scriptSig before Execute, in agreement with scriptCheck. -/
theorem returns_payloadUnexpected (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (present : 0 < (tx.inputWitness i).length)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : UnexpectedEntry p live respond m r old e (op :: tail)
      (tx.inputWitness i).length flags) :
    UnexpectedVerdict p live respond m r old (scriptCheck flags coins i tx) := by
  obtain ⟨env, fields, clean, push, minimal, witness, p2sh, stack, room, runtime,
    apart, free, image, first, second, size, support, allocations, helper, box, even⟩ := entry
  have small := Spend.payloadLength parse limit
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    simp only [List.length_cons] at small
    omega
  obtain ⟨plain, absent⟩ := Spend.pushNoTemplates parse pos
  have reject : scriptCheck flags coins i tx = false := by
    rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit, on]
    have nonempty := List.length_pos_iff_ne_nil.mp present
    simp [nonempty]
  refine ⟨returns_unexpected (sig := []) env e (.inr nonzero) clean push plain absent
    stack first.access.guard room runtime apart free image first second size
    (by decide) small support allocations minimal ?_ ?_ fields present helper box even, ?_⟩
  · rw [witness, on]
    decide
  · rw [p2sh, hash]
    decide
  intro t result execute
  obtain ⟨_, _, _, _, tab, _⟩ := result
  rw [tab, reject]
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.Execute
