import BtcLean.Impl.ISA.RV64.ExecuteZeroSpend
import BtcLean.Impl.ISA.X86.ExecuteZeroSpend
import BtcLean.Impl.ISA.RV64.VerifyZeroSpend
import BtcLean.Impl.ISA.X86.VerifyZeroSpend

/-!
  # Four linked returns for a single OP_0

  All four machines run with the same selected input and spent coin
  at the specification level. The machine relations describe the
  fields each client reads on this path. The code, heap, stack,
  permissions, flags and runtime responders are specific to each ABI.

  Checked claims:
  * With an empty scriptSig and a single OP_0, both constructor and
    Execute pairs and both VerifyScript calls return the same verdict
    as scriptCheck. That verdict is false for any flags and witness.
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

/-- The RV64 btcd entry conditions bind the empty unlocking script
and OP_0 followed by n OP_NOPs to the selected transaction input. -/
def ZeroNopsEntry (n : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0) : Prop :=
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
  Parsing p live m old (r 27) (r 10) (0 :: List.replicate n 97) ∧
  r 11 = Tokenizer.word (n + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  Transaction p live old (r 13) ∧ r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    ∃ during finalLive, ZeroCalls p live during finalLive respond m old vm main ra
      (r 27) (invoke s ra)

/-- The RV64 constructor and execution conditions for an empty
unlocking script and an OP_0 locking script at the selected input. -/
def ZeroEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0) : Prop :=
  ZeroNopsEntry 0 p live respond m r old ra e

end RV64.Execute

namespace X86.Execute

open BtcLean.Impl.ISA.X86.NewEngine

/-- The x86-64 btcd entry conditions bind the empty unlocking script
and OP_0 followed by n OP_NOPs to the selected transaction input. -/
def ZeroNopsEntry (n : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0) : Prop :=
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
  Parsing p live m old (r 14) (r 0) (0 :: List.replicate n 97) ∧
  r 3 = Tokenizer.word (n + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ Images p live old m ∧
  DispatchImages p live old m ∧ DropImages p live old m ∧ CheckImages p live old m ∧
  ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    ∃ during finalLive, ZeroCalls p live during finalLive respond m old fs vm main
      (r 5) ra (r 14) (invoke s ra)

/-- The x86-64 constructor and execution conditions include the
two canonical return links and the zero XMM15 register. -/
def ZeroEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0) : Prop :=
  ZeroNopsEntry 0 p live respond m r f old fs ra e

end X86.Execute

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
open Eval.Copy (ViaCopy Success)

/-- The RV64 Core verifier has a resolved fill helper, a one-item
allocation and release contract and two represented scripts. -/
def ZeroEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp fn : Word) : Prop :=
  ∃ guard canary data stop, Loaded p m bias sp (r 15) fn ∧ Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1 ∧ r 13 &&& 32 = 0 ∧ r 13 &&& 64 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [0] ∧
    Zero p live remaining m bias sp guard canary r ∧
    ZeroHeap p live remaining fn response bias sp guard r m

/-- Core RV64 performs four fills, copies the empty item, releases
its storage and retires a checked return with the specified result. -/
def ZeroRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp fn : Word)
    (verdict : Bool) : Prop :=
  ∃ s t mid back fresh,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t ∧
    Success p live s.regs s.mem (child sp) fresh t ∧ CheckedTrace p t mid ∧
    ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
    Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
      out.regs 10 = 0 ∧ out.regs 10 = (if verdict then 1 else 0) ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
      ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
        Outside sp (r 15) a k → readLE out.mem a k = readLE m a k)

end RV64.Verify

namespace X86.Verify

open Eval.Copy (Via Success)

/-- The x86-64 Core verifier receives the two represented scripts,
initialized guards and a one-item allocation and release contract. -/
def ZeroEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) : Prop :=
  ∃ canary data stop, Context p m bias sp fs (r 9) canary ∧ WitnessReady p m bias sp ∧
    r 4 = sp + 2632 ∧ Link p m sp (r 9) ret ∧ r 1 &&& 32 = 0 ∧
    (r 1).truncate 32 &&& 64 = 0 ∧ EmptyScript p m sp (r 9) (r 7) ∧
    Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [0] ∧
    Zero p live remaining m bias sp low fs canary r ∧
    ZeroHeap p live remaining response bias sp low fs r f m

/-- Core x86-64 copies the empty item, releases its storage and
retires a checked return with the specified verdict and status two. -/
def ZeroRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (verdict : Bool) : Prop :=
  ∃ s t mid back fresh,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t ∧
    Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
      fresh t ∧
    CheckedTrace p t mid ∧
    ViaDelete p remaining response (bias + coreAMD64VerifyScriptBase) sp 836 fresh 24 mid back ∧
    Returns p back (fun out => out.regs 0 = 0 ∧
      Returned r remaining m sp low fs ret verdict 2 out)

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For a selected input with an empty scriptSig and a single OP_0
in its spent scriptPubKey, the four linked executions return the same
false verdict as scriptCheck. Each result retains the checked returns
and the runtime transitions for its own ABI. -/
theorem agree_zero {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0])
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.ZeroEntry pr keepR runR mr gr grsp grlink er)
    (goX : X86.Execute.ZeroEntry px keepX runX mx gx fg gxsp gxfs gxlink ex)
    (coreR : RV64.Verify.ZeroEntry cr liveR endR coreRunR nr vr vrbias vrsp fn)
    (coreX : X86.Verify.ZeroEntry cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.Execute.ZeroRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.ZeroRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.ZeroRun cr liveR endR coreRunR nr vr vrbias vrsp fn verdict ∧
      X86.Verify.ZeroRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_zero flags ordered selected spent sig pk, ?_, ?_, ?_, ?_⟩
  · obtain ⟨env, clean, push, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, table,
      drop, checks, link, copies⟩ := goR
    exact RV64.Execute.returns_zero flags ordered selected spent sig pk env er clean push
      minimal witness stack room runtime apart free first second size support alloc src
      even images code dispatch table drop checks grlink link copies
  · obtain ⟨env, clean, push, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, drop, checks,
      link, copies⟩ := goX
    exact X86.Execute.returns_zero flags ordered selected spent sig pk env ex clean push
      minimal witness stack lo hi room runtime apart free first second size support alloc
      src canonical images code drop checks gxlink link copies
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, zero, heap⟩ := coreR
    exact RV64.Verify.returns_zero (flags := flags) ordered selected spent sig pk loaded
      frames env runtime ready stack link off minimal unlock locking zero heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, minimal, unlock, locking,
    zero, heap⟩ := coreX
  exact X86.Verify.returns_zero (flags := flags) ordered selected spent sig pk ctx warm
    stack link off minimal unlock locking zero heap

end Spend

end BtcLean.Impl.ISA
