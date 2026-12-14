import BtcLean.Impl.ISA.X86.ExecutePushOverLimit
import BtcLean.Impl.ISA.X86.ExecutePushAbsent
import BtcLean.Impl.ISA.X86.ExecutePushUnexpected

/-!
  # The first excess push with witness checking on x86-64

  Neither template matches a locking sequence that starts with
  a nonempty data push. NewEngine still checks for a witness
  before returning an engine.

  Checked claims:
  * With an empty witness, the linked execution reaches the
    first excess push and returns the stack size error.
  * With a nonempty witness, the constructor rejects first.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs ra : Word} {respond : State → Option State} {f : Flags}
  {bytes : List UInt8} {tokens : List Script.Token}

/-- The witness fields and script representation describe the
selected input. On this path the runtime supplies the stack size
error conversion instead of the final Boolean check. -/
def PushLimitAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) (witnessCount : Nat) (flags : Script.Flags) : Prop :=
  e.WitnessFields live witnessCount ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh ∧
  Loaded live old m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size) ∧
  Loaded live old m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size) ∧
  Setup p live old m ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
  StackClearAt true live old ∧ ParserImage p live m old (r 14) ∧
  ParseInput p live m old (r 14) e.script e.cap [] ∧
  ParseInput p live m old (r 14) (r 0) (r 1) pk ∧
  r 3 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ Images p live old m ∧ DispatchImages p live old m ∧
  DepthImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧
    ∃ protect, RejectLive live protect old vm ∧ Runtime p respond protect (invoke s ra)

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
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : PushLimitAbsentEntry p live respond m r f old fs ra e bytes
      (tx.inputWitness i).length flags) :
    PushOverLimitRun p live respond m r f old fs e.script e.cap ra bytes tokens
      (scriptCheck flags coins i tx) := by
  obtain ⟨observed, witness, p2sh, build, test, env, clean, pushOnly, minimal, stack, low, high,
    canonical, runtime, apart, free, image, first, second, length, support, allocations,
    src, images, code, box, link, calls⟩ := entry
  have nil : tx.inputWitness i = [] := List.isEmpty_iff.mp empty
  rw [nil, List.length_nil] at observed
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨ordinary, absent⟩ := seq.noTemplates
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_witnessAbsent (sig := []) env e observed (.inr nonzero) clean pushOnly minimal
      (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
      free image first second length (by decide) size support allocations build test src
  obtain ⟨outside, _, regions, run⟩ := calls vm pair main alt s ret
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushOverLimit ret env images image second code stack
      (fun a n span gap => (free a n span gap).clear)
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      outside rfl length rfl size seq depth box ra link regions run⟩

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
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : UnexpectedEntry p live respond m r f old fs e bytes
      (tx.inputWitness i).length flags) :
    UnexpectedVerdict p live respond m r f old fs e.script e.cap
      (tx.inputWitness i).length (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, push, minimal, witness, p2sh, stack, low, high, canonical, runtime,
    apart, free, image, first, second, length, support, allocations, helpers, box⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨ordinary, absent⟩ := seq.noTemplates
  refine ⟨returns_unexpected (sig := []) env e observed present (.inr nonzero) clean push minimal
    (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
    free image first second length (by decide) size support allocations helpers box, ?_⟩
  intro t result execute
  obtain ⟨_, _, _, _, _, _, _, _, tab, _⟩ := result
  rw [tab, ite_eq_right (by decide),
    Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]

end BtcLean.Impl.ISA.X86.Execute
