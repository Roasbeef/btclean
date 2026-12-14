import BtcLean.Impl.ISA.Spend.ZeroAgreement
import BtcLean.Impl.ISA.RV64.ExecuteNops
import BtcLean.Impl.ISA.X86.ExecuteNops
import BtcLean.Impl.ISA.RV64.VerifyZeroNops
import BtcLean.Impl.ISA.X86.VerifyZeroNops

/-!
  # Four linked rejections after OP_0 and a nonempty NOP suffix

  The four entries bind the same number of trailing OP_NOPs to
  the selected locking script. Each runtime has its own heap,
  memory permissions, responder and calling convention.

  Checked claims:
  * For one through 201 NOPs after OP_0 and an empty scriptSig,
    the four checked returns and scriptCheck agree on rejection.
  * The conclusion retains the calls, frames and status of each
    individual execution under its entry and runtime conditions.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)

/-- The RV64 Core verifier has a resolved fill helper, a one-item
allocation and release contract and two represented scripts.
The allocation preserves the reader and the full NOP suffix. -/
def ZeroNopsEntry (n : Nat) (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp fn : Word) : Prop :=
  ∃ guard canary data stop, Loaded p m bias sp (r 15) fn ∧ Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1 ∧ r 13 &&& 32 = 0 ∧ r 13 &&& 64 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop
      (0 :: List.replicate n 97) ∧
    CountData p m (bias + coreRV64EvalScriptBase) sp (r 15) ∧
    Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size ∧
    Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size ∧
    Span live (r 11) 32 ∧ DisjointRead (child sp + -112) 112 (r 11) 32 ∧
    Span live data (n + 1) ∧ Span p.readable data (n + 1) ∧
    Zero p live remaining m bias sp guard canary r ∧
    ZeroHeap p live remaining fn response bias sp guard r m

end RV64.Verify

namespace X86.Verify

/-- The x86-64 Core verifier receives the two represented scripts,
initialized guards and a one-item allocation and release contract.
The reader and dispatch table remain live after copying the item. -/
def ZeroNopsEntry (n : Nat) (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) : Prop :=
  ∃ canary data stop, Context p m bias sp fs (r 9) canary ∧ WitnessReady p m bias sp ∧
    r 4 = sp + 2632 ∧ Link p m sp (r 9) ret ∧ r 1 &&& 32 = 0 ∧
    (r 1).truncate 32 &&& 64 = 0 ∧ EmptyScript p m sp (r 9) (r 7) ∧
    Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (0 :: List.replicate n 97) ∧
    ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (0 :: List.replicate n 97 : List UInt8).length ∧
    Zero p live remaining m bias sp low fs canary r ∧
    ZeroHeap p live remaining response bias sp low fs r f m

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For a selected input with an empty scriptSig spending
OP_0 followed by one through 201 OP_NOPs, both btcd constructors
succeed. Both Execute calls and both Core verifiers reject the spend,
matching scriptCheck. Each result retains the checked calls and returns. -/
theorem agree_zeroNops {n : Nat} {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (positive : 0 < n) (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.ZeroNopsEntry n pr keepR runR mr gr grsp grlink er)
    (goX : X86.Execute.ZeroNopsEntry n px keepX runX mx gx fg gxsp gxfs gxlink ex)
    (coreR : RV64.Verify.ZeroNopsEntry n cr liveR endR coreRunR nr vr vrbias vrsp fn)
    (coreX : X86.Verify.ZeroNopsEntry n cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.Execute.ZeroRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.ZeroRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.ZeroRun cr liveR endR coreRunR nr vr vrbias vrsp fn verdict ∧
      X86.Verify.ZeroRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_zeroNops flags bound ordered selected spent sig pk, ?_, ?_, ?_, ?_⟩
  · obtain ⟨env, clean, push, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, table,
      drop, checks, link, copies⟩ := goR
    exact RV64.Execute.returns_zeroNops flags positive bound ordered selected spent sig pk
      env er clean push minimal witness stack room runtime apart free first second size
      support alloc src even images code dispatch table drop checks grlink link copies
  · obtain ⟨env, clean, push, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, drop, checks,
      link, copies⟩ := goX
    exact X86.Execute.returns_zeroNops flags positive bound ordered selected spent sig pk
      env ex clean push minimal witness stack lo hi room runtime apart free first second size
      support alloc src canonical images code drop checks gxlink link copies
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, constants, table, reader, object, apart,
      script, readable, zero, heap⟩ := coreR
    exact RV64.Verify.returns_zeroNops flags positive bound ordered selected spent sig pk
      loaded frames env runtime ready stack link off minimal unlock locking constants table
      reader object apart script readable zero heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, minimal, unlock, locking,
    inputs, zero, heap⟩ := coreX
  exact X86.Verify.returns_zeroNops (flags := flags) bound ordered selected spent sig pk
    ctx warm stack link off minimal unlock locking inputs zero heap

end Spend

end BtcLean.Impl.ISA
