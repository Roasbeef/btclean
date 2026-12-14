import BtcLean.Impl.ISA.RV64.ExecuteSplitRun
import BtcLean.Impl.ISA.RV64.EngineParseComplete
import BtcLean.Impl.ISA.Spend.SplitPush

/-!
  # One data push on each side of the script boundary

  The selected input supplies a nonempty unlocking script and its
  coin supplies a nonempty locking script. The specification executes
  each program independently on the same main stack.

  Checked claims:
  * The linked constructor returns the engine and a nil error.
  * Execute switches scripts, retains the first item and returns
    the selected scriptCheck verdict with one item left.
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
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- The nil-error constructor return supplies the engine for both
steps of the checked Execute path. -/
def SplitPushRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script len sigCap ra : Word) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s, Returned p live respond old vm pair main alt r m script len sigCap s ∧
    SplitPushReturn p live respond m old vm ra (r 27) (invoke s ra) verdict

/-- Both scripts are represented in the original machine state,
with all policy and witness flags clear. The first DropN conversion
protects the complete script pair while the second protects both slots. -/
def SplitPushEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    {n : Nat} (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count n)
    (sig pk : List UInt8) : Prop :=
  n = sig.length ∧
  Setup p live old m ∧
  (r 15).truncate 32 = 0 ∧
  r 2 = old + 200 ∧
  Objects p live respond old r m ∧
  (∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ ParserImage p live m old (r 27) ∧
  ParseInput p live m old (r 27) e.script e.cap sig ∧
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
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s,
    Returned p live respond old vm pair main alt r m e.script (word sig.length) e.cap s →
    DisjointRead (dispatchBase old) 136 pair 48 ∧
    DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
    SplitPushCalls p live respond m old vm pair main ra (r 27) (invoke s ra)

open BtcLean.Script in
/-- One nonempty data push in each script gives the independent
selected scriptCheck result in the checked btcd RV64 execution.
The machine flags are zero. The specification also permits witness
checking when the selected witness is empty. -/
theorem returns_splitPush (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = bytes) (locking : coin.output.scriptPubKey.code.val = pk)
    (unlock : Spend.PushSequence bytes [token]) (lock : Spend.PushSequence pk [next])
    (sigSmall : bytes.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i
      tx.body.inputs.val.length bytes.length)
    (entry : SplitPushEntry p live respond m r old ra e bytes pk) :
    SplitPushRun p live respond m r old e.script (word bytes.length) e.cap ra
      (scriptCheck flags coins i tx) := by
  obtain ⟨_, env, zero, stack, runtime, apart, free, image, first, second, length,
    support, allocations, src, even, images, code, dispatch, table, drop, checks, link,
    calls⟩ := entry
  obtain ⟨nonempty, _⟩ := unlock.singleRead
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    simp [word] at len
    omega
  have off (bit : Word) : ((r 15).truncate 32).zeroExtend 64 &&& bit = 0 := by
    rw [zero]
    simp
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
    returns_unlessHash (sig := bytes) env e (.inl nz) (off 32) (off 1024) (.inl (off 1))
      stack first.access.guard room runtime apart free image first second length sigSmall
      pkSmall support allocations (off 256) (off 4096) src even
  obtain ⟨away, frame, array, responses⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Script.castToBool next.data := by
    rw [Spend.scriptCheck_splitPush flags ordered selected spent sig locking unlock lock
      sigSmall pkSmall]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executeSplitPush ret env images image first second code dispatch table stack free apart away
      frame array drop checks (off 32) link length unlock lock sigSmall pkSmall responses⟩

end BtcLean.Impl.ISA.RV64.Execute
