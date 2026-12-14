import BtcLean.Impl.ISA.RV64.ExecuteDepthRun
import BtcLean.Impl.ISA.RV64.EngineParseComplete
import BtcLean.Impl.ISA.Spend.PushSequenceOverLimit

/-!
  # The RV64 btcd spend with 1,001 data pushes

  The constructor receives an empty scriptSig and a fully encoded
  locking script. Its ordinary path allocates an engine, script pair
  and two stacks. The 1,003-slot main allocation has room for every
  push. Only the error conversion needs a response during Execute.

  Checked claims:
  * The linked constructor returns a usable engine. Execute returns
    error 16 on the first depth above 1,000.
  * The observed verdict agrees with scriptCheck for the selected
    input. Both reject regardless of the final payload's truth.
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

/-- The linked constructor returns the engine that performs every
push of the locking script and returns the depth error. -/
def PushOverLimitRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word)
    (bytes : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s, Returned p live respond old vm pair main alt r m script 0 cap s ∧
    DepthReturn p live respond m old vm main ra (r 27) (r 10) 1 bytes (r 12).toNat
      tokens (invoke s ra) verdict

/-- The machine represents the script pair with CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS off. The runtime supplies
the constructor allocations and reached error conversion. -/
def PushOverLimitEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) : Prop :=
  Setup p live old m ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0 ∧
  r 2 = old + 200 ∧
  Objects p live respond old r m ∧
  (∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ ParserImage p live m old (r 27) ∧
  ParseInput p live m old (r 27) e.script e.cap [] ∧
  ParseInput p live m old (r 27) (r 10) (r 12) pk ∧
  r 11 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  Transaction p live old (r 13) ∧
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
/-- With an empty scriptSig and 1,001 nonempty pushes, the ordinary
constructor succeeds and Execute returns the stack-size error.
The verdict equals scriptCheck for any specification flags because
the stack error precedes the final Boolean and witness tests. -/
theorem returns_pushSequenceOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : PushOverLimitEntry p live respond m r old ra e bytes) :
    PushOverLimitRun p live respond m r old e.script e.cap ra bytes tokens
      (scriptCheck flags coins i tx) := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, box,
    link, calls⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr seq.noTemplates.1)
      stack first.access.guard room runtime apart free image first second length (by decide)
      size support allocations minimal witness src even
  obtain ⟨frame, array, protect, regions, runtime'⟩ := calls vm pair main alt s ret
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  exact executePushOverLimit ret env images image second code dispatch table stack free apart
    frame array (by simp) (by simpa using length) (by simp) size seq depth box ra link regions
    runtime'

end BtcLean.Impl.ISA.RV64.Execute
