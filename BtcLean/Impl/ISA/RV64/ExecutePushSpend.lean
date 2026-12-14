import BtcLean.Impl.ISA.RV64.ExecutePushRun
import BtcLean.Impl.ISA.RV64.EngineParseComplete

/-!
  # RV64 btcd spends on nonempty sequences of data pushes.

  The selected input has an empty unlocking script. Every token
  in the locking script pushes one to 520 bytes. No push sequence
  can match either the P2SH or witness-program template.

  Checked claims:
  * NewEngine returns an engine and nil error. Execute returns
    nil or ErrEvalFalse according to the last pushed payload.
  * The observed interface agrees with scriptCheck under the
    stated flags and witness condition.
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

/-- The checked constructor returns a usable engine and Execute
returns the given verdict on that very engine. -/
def PushSequenceRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word)
    (depth : Nat) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s, Returned p live respond old vm pair main alt r m script 0 cap s ∧
    PushSequenceReturn p live respond m old vm ra (r 27) (invoke s ra) depth verdict

/-- The machine represents the script pair with CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS off. The runtime supplies
the constructor allocations and reached error conversions. -/
def PushSequenceEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) (depth : Nat) : Prop :=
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
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
    PushSequenceCalls p live respond m old vm main ra (r 27) (invoke s ra) depth

open BtcLean.Script in
/-- A nonempty locking script of at most 1,000 nonempty data
pushes and an empty scriptSig give the same verdict in the
linked RV64 constructor and Execute as in scriptCheck. The
specification allows witness checks with an empty witness. -/
theorem returns_pushSequence (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : PushSequenceEntry p live respond m r old ra e bytes tokens.length) :
    PushSequenceRun p live respond m r old e.script e.cap ra tokens.length
      (scriptCheck flags coins i tx) := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, drop,
    checks, link, calls⟩ := entry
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
  obtain ⟨frame, array, responses⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Spend.pushTruth tokens := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushVerdict ret env images image second code dispatch table stack free apart frame
      array length nonempty size seq depth drop checks clean link responses⟩

end BtcLean.Impl.ISA.RV64.Execute
