import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.Spend.NumberSuffixUnexpected

/-!
  # RV64 push sequences with an unexpected witness.

  A nonempty data push rules out both P2SH and a native witness
  program. The constructor sees a positive selected witness count
  and rejects before Execute is called.

  Checked claims:
  * The rejection agrees with scriptCheck regardless of the
    last pushed payload or the unused Execute continuation.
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
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

open BtcLean.Script in
/-- With WITNESS and P2SH on, the checked constructor rejects
a positive selected witness count on a nonempty locking sequence
of data pushes and empty scriptSig, agreeing with scriptCheck. -/
theorem returns_pushSequenceUnexpected (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (present : 0 < (tx.inputWitness i).length)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : UnexpectedEntry p live respond m r old e bytes
      (tx.inputWitness i).length flags) :
    UnexpectedVerdict p live respond m r old (scriptCheck flags coins i tx) := by
  obtain ⟨env, fields, clean, push, minimal, witness, p2sh, stack, room, runtime,
    apart, free, image, first, second, length, support, allocations, helper, box, even⟩ := entry
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨plain, absent⟩ := seq.noTemplates
  have reject : scriptCheck flags coins i tx = false := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth, on]
    have witnessPresent := List.length_pos_iff_ne_nil.mp present
    simp [witnessPresent]
  refine ⟨returns_unexpected (sig := []) env e (.inr nonzero) clean push plain absent
    stack first.access.guard room runtime apart free image first second length
    (by decide) size support allocations minimal ?_ ?_ fields present helper box even, ?_⟩
  · rw [witness, on]
    decide
  · rw [p2sh, hash]
    decide
  intro t result execute
  obtain ⟨_, _, _, _, tab, _⟩ := result
  rw [tab, reject]
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.Execute
