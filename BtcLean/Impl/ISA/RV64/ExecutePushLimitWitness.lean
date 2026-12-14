import BtcLean.Impl.ISA.RV64.ExecutePushOverLimit
import BtcLean.Impl.ISA.RV64.ExecutePushAbsent
import BtcLean.Impl.ISA.RV64.ExecutePushUnexpected

/-!
  # The first excess push with witness checking on RV64

  Neither template matches a locking sequence that starts with
  a nonempty data push. NewEngine still checks for a witness
  before returning an engine.

  Checked claims:
  * With an empty witness, the linked execution reaches the
    first excess push and returns the stack size error.
  * With a nonempty witness, the constructor rejects first.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {old ra : Word}
  {live : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {tokens : List Script.Token}

/-- The witness fields and script representation describe the
selected input. On this path the runtime supplies the stack size
error conversion instead of the final Boolean check. -/
def PushLimitAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) (witnessCount : Nat) (flags : Script.Flags) : Prop :=
  Setup p live old m ∧ e.WitnessFields live witnessCount ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 4096 = (if flags.witness then 4096 else 0) ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1 = (if flags.p2sh then 1 else 0) ∧
  r 2 = old + 200 ∧ (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat ∧
  Objects p live respond old r m ∧
  (∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ ParserImage p live m old (r 27) ∧
  ParseInput p live m old (r 27) e.script e.cap [] ∧
  ParseInput p live m old (r 27) (r 10) (r 12) pk ∧
  r 11 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  BuildWitness.CheckImage p live m old ∧ Transaction p live old (r 13) ∧
  r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DepthImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
    ∃ protect, DepthLive live protect old vm ∧ Runtime p respond protect (invoke s ra)

open BtcLean.Script in
/-- An empty selected witness lets NewEngine create the engine.
The 1,001st push then forces Execute to reject with the stack size
error regardless of the final payload. -/
theorem returns_pushLimitAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : PushLimitAbsentEntry p live respond m r old ra e bytes
      (tx.inputWitness i).length flags) :
    PushOverLimitRun p live respond m r old e.script e.cap ra bytes tokens
      (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, room, runtime, apart,
    free, image, first, second, length, support, allocations, helper, src, even, images, code,
    dispatch, table, box, link, calls⟩ := entry
  have nil : tx.inputWitness i = [] := List.isEmpty_iff.mp empty
  rw [nil, List.length_nil] at observed
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨plain, absent⟩ := seq.noTemplates
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_witnessAbsent (sig := []) env e (.inr nonzero) clean pushOnly plain absent
      stack second.access.guard room runtime apart free image first second length
      (by decide) size support allocations minimal (by rw [witness, on]; decide)
      (by rw [p2sh, hash]; decide) observed helper src even
  obtain ⟨frame, array, protect, regions, runtime'⟩ := calls vm pair main alt s ret
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  exact executePushOverLimit ret env images image second code dispatch table stack free apart
    frame array (by simp) (by simpa using length) (by simp) size seq depth box ra link regions
    runtime'

open BtcLean.Script in
/-- A nonempty selected witness makes the constructor reject
before Execute can observe the first excess item. -/
theorem returns_pushLimitUnexpected (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (present : 0 < (tx.inputWitness i).length)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : UnexpectedEntry p live respond m r old e bytes
      (tx.inputWitness i).length flags) :
    UnexpectedVerdict p live respond m r old (scriptCheck flags coins i tx) := by
  obtain ⟨env, fields, clean, push, minimal, witness, p2sh, stack, room, runtime,
    apart, free, image, first, second, length, support, allocations, helper, box, even⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨plain, absent⟩ := seq.noTemplates
  refine ⟨returns_unexpected (sig := []) env e (.inr nonzero) clean push plain absent
    stack first.access.guard room runtime apart free image first second length
    (by decide) size support allocations minimal ?_ ?_ fields present helper box even, ?_⟩
  · rw [witness, on]
    decide
  · rw [p2sh, hash]
    decide
  intro t result execute
  obtain ⟨_, _, _, _, tab, _⟩ := result
  rw [tab,
    Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.Execute
