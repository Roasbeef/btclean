import BtcLean.Impl.ISA.RV64.ExecutePositiveSpend
import BtcLean.Impl.ISA.X86.ExecutePositiveSpend
import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.X86.VerifyPositiveSpend

/-!
  # Four linked returns for a positive Script constant

  All four machines run with the same selected input and spent coin
  at the specification level. The machine relations describe the
  fields each client reads on this path. The code, heap, stack,
  permissions, flags and runtime responders are specific to each ABI.

  Checked claims:
  * With an empty scriptSig and a single OP_1 through OP_16, both
    constructor and Execute pairs and both VerifyScript calls agree
    with scriptCheck if witness checking is off or the witness is empty.
    Under those conditions all four accept.
  * Each result retains the individual checked returns, memory
    guarantees and the concrete runtime transitions.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess TextAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

namespace RV64.Execute

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.TokenizerImages (btcdRV64OpcodesBase)

/-- The RV64 entry supplies a positive constant, its OP_NOP suffix,
and the runtime contracts for both calls. -/
def NumberSuffixEntry (length : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (op : UInt8) (n : Nat) : Prop :=
  Setup p live old m ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0 ∧
  r 2 = old + 200 ∧ (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat ∧
  Objects p live respond old r m ∧
  (∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ Parsing p live m old (r 27) e.script [] ∧
  Parsing p live m old (r 27) (r 10) (op :: List.replicate length 97) ∧
  r 11 = Tokenizer.word (length + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  Transaction p live old (r 13) ∧ r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
    (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size) ∧
  Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size) ∧
  (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)

/-- The RV64 constructor and execution conditions for an empty
unlocking script and one positive constant at the selected input. -/
def PositiveEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (op : UInt8) (n : Nat) : Prop :=
  NumberSuffixEntry 0 p live respond m r old ra e op n

end RV64.Execute

namespace X86.Execute

open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)

/-- The x86-64 entry supplies a positive constant, its OP_NOP suffix,
and the runtime contracts for both calls. -/
def NumberSuffixEntry (length : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (op : UInt8) (n : Nat) : Prop :=
  Setup p live old m ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧
  (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat ∧ Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ Parsing p live m old (r 14) e.script [] ∧
  Parsing p live m old (r 14) (r 0) (op :: List.replicate length 97) ∧
  r 3 = Tokenizer.word (length + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ Images p live old m ∧
  DispatchImages p live old m ∧
  Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
    (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size) ∧
  Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size) ∧
  (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat ∧
  DropImages p live old m ∧ CheckImages p live old m ∧
  ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n (invoke s ra)

/-- The x86-64 constructor and execution conditions include the
two canonical return links and the zero XMM15 register. -/
def PositiveEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (op : UInt8) (n : Nat) : Prop :=
  NumberSuffixEntry 0 p live respond m r f old fs ra e op n

end X86.Execute

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
open Eval.Numeric (Both Success)

/-- Core RV64 receives the two scripts and the linked allocation
and release contracts. When witness checks apply, the witness
vector agrees with the selected input on emptiness. -/
def PositiveEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp low fn : Word)
    (op : UInt8) (n : Nat) (flags : BtcLean.Script.Flags) (items : List (List UInt8)) : Prop :=
  ∃ guard canary data stop, Loaded p m bias sp (r 15) fn ∧ Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1 ∧ r 13 &&& 32 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [op] ∧
    Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n ∧
    Suffix p live remaining m bias sp low guard r flags items ∧
    PositiveHeap p live remaining fn response bias sp low guard r m

/-- Core RV64 calls the fill helper four times, constructs a number
and stack, releases both allocations and returns the observed verdict. -/
def PositiveRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp low fn : Word)
    (n : Nat) (ok : Bool) : Prop :=
  ∃ s t u buf fresh,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
    Success p live s.regs s.mem low (child sp) n buf fresh t ∧
    CheckedTrace p t u ∧
    ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
      (Returned r remaining m sp low ok (finalCode ok))

end RV64.Verify

namespace X86.Verify

open Eval.Numeric (Both Success)

/-- Core x86-64 receives the two scripts and the linked numeric
and release contracts. When witness checks apply, the witness
vector agrees with the selected input on emptiness. -/
def PositiveEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (op : UInt8) (n : Nat) (flags : BtcLean.Script.Flags)
    (items : List (List UInt8)) : Prop :=
  ∃ canary data stop, Context p m bias sp fs (r 9) canary ∧ WitnessReady p m bias sp ∧
    r 4 = sp + 2632 ∧ Link p m sp (r 9) ret ∧ r 1 &&& 32 = 0 ∧
    EmptyScript p m sp (r 9) (r 7) ∧
    Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [op] ∧
    PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n ∧
    Suffix p live remaining m bias sp low fs r flags items ∧
    PositiveHeap p live remaining response bias sp low fs r f m

/-- Core x86-64 constructs a number and stack, releases both
allocations and returns the observed verdict and optional status. -/
def PositiveRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (n : Nat) (ok : Bool) : Prop :=
  ∃ s t u buf fresh,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh s t ∧
    Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
      n buf fresh t ∧
    CheckedTrace p t u ∧
    ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh buf 1 u
      (Returned r remaining m sp low fs ret ok (finalCode ok))

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For an empty selected scriptSig and a single OP_1 through OP_16
in its spent scriptPubKey, all four linked executions return the true
verdict of scriptCheck when witness checking is off or the witness is
empty. Each result retains its checked returns and runtime transitions. -/
theorem agree_positive {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.PositiveEntry pr keepR runR mr gr grsp grlink er op n)
    (goX : X86.Execute.PositiveEntry px keepX runX mx gx fg gxsp gxfs gxlink ex op n)
    (coreR : RV64.Verify.PositiveEntry cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn
      op n flags (tx.inputWitness i))
    (coreX : X86.Verify.PositiveEntry cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
      op n flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = true ∧
      RV64.Execute.PositiveRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.PositiveRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.PositiveRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn n verdict ∧
      X86.Verify.PositiveRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
        n verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scriptCheck_positive flags ordered selected spent sig pk pos bound opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  · obtain ⟨env, clean, pushOnly, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, push, elem,
      deeper, table, drop, checks, link, calls⟩ := goR
    exact RV64.Execute.returns_positive flags ordered selected spent sig pk pos bound opcode
      allowed env er clean pushOnly minimal witness stack room runtime apart free first second
      size support alloc src even images code dispatch push elem deeper table drop checks
      grlink link calls
  · obtain ⟨env, clean, pushOnly, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, push, elem, deeper,
      drop, checks, link, calls⟩ := goX
    exact X86.Execute.returns_positive flags ordered selected spent sig pk pos bound opcode
      allowed env ex clean pushOnly minimal witness stack lo hi room runtime apart free first
      second size support alloc src canonical images code push elem deeper drop checks gxlink
      link calls
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, unlock, locking, num, suffix, heap⟩ := coreR
    exact RV64.Verify.returns_positive (flags := flags) ordered selected spent sig pk
      pos bound opcode loaded frames env runtime ready stack link off unlock locking num suffix heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, unlock, locking, num, suffix,
    heap⟩ := coreX
  exact X86.Verify.returns_positive (flags := flags) ordered selected spent sig pk
    pos bound opcode ctx warm stack link off unlock locking num suffix heap

end Spend

end BtcLean.Impl.ISA
