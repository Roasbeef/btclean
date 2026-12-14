import BtcLean.Impl.ISA.Spend.ZeroNopsAgreement
import BtcLean.Impl.ISA.RV64.ExecuteOverLimit
import BtcLean.Impl.ISA.X86.ExecuteOverLimit
import BtcLean.Impl.ISA.RV64.VerifyZeroOverLimit
import BtcLean.Impl.ISA.X86.VerifyOverZero

/-!
  # Four checked rejections at the first excess OP_NOP after OP_0

  All four entries represent the same selected input and locking
  script. Each machine has its own memory, permissions and runtime.
  Both Core verifiers reuse the entry conditions for the NOP loop.
  The x86-64 verifier also needs its linked failure branch.

  Checked claims:
  * With empty scriptSig and OP_0 followed by exactly 202 OP_NOPs,
    scriptCheck and all four linked executions reject the spend.
  * Each btcd constructor succeeds before Execute returns error 15.
    Each Core verifier releases the empty item and reports status
    six when the caller supplies a status pointer.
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

/-- The RV64 btcd constructor and dispatcher receive an empty
scriptSig and one opcode followed by 202 OP_NOPs. -/
def OverEntry (op : UInt8) (p : Permissions) (live : Word → Prop)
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
  Parsing p live m old (r 27) (r 10) (op :: List.replicate 202 97) ∧
  r 11 = Tokenizer.word 203 ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  Transaction p live old (r 13) ∧ r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DropImages p live old m ∧ ra &&& ~~~1 = ra

/-- After construction, the RV64 OP_0 path requires the runtime
to copy the operation count error. -/
def ZeroOverEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0) : Prop :=
  OverEntry 0 p live respond m r old ra e ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    ∃ during, OverCalls p live during respond old vm main (invoke s ra)

end RV64.Execute

namespace X86.Execute

open BtcLean.Impl.ISA.X86.NewEngine

/-- The x86-64 btcd constructor and dispatcher receive an empty
scriptSig and one opcode followed by 202 OP_NOPs. -/
def OverEntry (op : UInt8) (p : Permissions) (live : Word → Prop)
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
  Parsing p live m old (r 14) (r 0) (op :: List.replicate 202 97) ∧
  r 3 = Tokenizer.word 203 ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ Images p live old m ∧
  DispatchImages p live old m ∧ DropImages p live old m ∧
  ra.toNat < 2 ^ 47

/-- After construction, the x86-64 OP_0 path requires the runtime
to copy the operation count error. -/
def ZeroOverEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0) : Prop :=
  OverEntry 0 p live respond m r f old fs ra e ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    ∃ during, OverCalls p live during respond old vm main (invoke s ra)

end X86.Execute

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)

/-- Core RV64 reports the operation count error after four fills,
the stack allocation and its matching release. -/
def ZeroOverRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp fn : Word)
    (verdict : Bool) : Prop :=
  ∃ s t mid back fresh,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    Eval.Copy.ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t ∧
    StackMove.Allocation live p fresh ∧ Eval.OverItem live s.regs s.mem (child sp) fresh 0 0 t ∧
    CheckedTrace p t mid ∧
    ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
    Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
      out.regs 10 = 0 ∧
      out.regs 10 = (if verdict then 1 else 0) ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 6) ∧
      ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
        Outside sp (r 15) a k → readLE out.mem a k = readLE m a k)

end RV64.Verify

namespace X86.Verify

/-- Core x86-64 reports the operation count error after copying
and releasing the empty item. -/
def ZeroOverRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (verdict : Bool) : Prop :=
  ∃ s t fresh,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    Eval.Copy.Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t ∧
    StackMove.Allocation live p fresh ∧
    Eval.CountFailure (fun out => Core.Output.Header out fresh 0 0 0)
      live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523) fresh t ∧
    ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh 0 0 t
      (Returned r remaining m sp low fs ret verdict 6)

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For a selected input with empty scriptSig spending OP_0 followed
by exactly 202 OP_NOPs, both btcd constructors succeed and both
Execute calls return error 15. Both Core verifiers return false with
optional status six. All four runs agree with scriptCheck. -/
theorem agree_zeroOverLimit {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.ZeroOverEntry pr keepR runR mr gr grsp grlink er)
    (goX : X86.Execute.ZeroOverEntry px keepX runX mx gx fg gxsp gxfs gxlink ex)
    (coreR : RV64.Verify.ZeroNopsEntry 202 cr liveR endR coreRunR nr vr vrbias vrsp fn)
    (coreX : X86.Verify.ZeroNopsEntry 202 cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret)
    (image : X86.Verify.FailureImage cx liveX nx (vxbias + coreAMD64VerifyScriptBase)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.Execute.OverRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.OverRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.ZeroOverRun cr liveR endR coreRunR nr vr vrbias vrsp fn verdict ∧
      X86.Verify.ZeroOverRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_zeroOverLimit flags ordered selected spent sig pk, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨env, clean, push, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, table,
      drop, link⟩, copies⟩ := goR
    exact RV64.Execute.returns_zeroOverLimit flags ordered selected spent sig pk
      env er clean push minimal witness stack room runtime apart free first second size
      support alloc src even images code dispatch table drop grlink link copies
  · obtain ⟨⟨env, clean, push, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, drop, link⟩,
      copies⟩ := goX
    exact X86.Execute.returns_zeroOverLimit flags ordered selected spent sig pk
      env ex clean push minimal witness stack lo hi room runtime apart free first second size
      support alloc src canonical images code drop gxlink link copies
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, constants, table, reader, object, apart,
      script, readable, zero, heap⟩ := coreR
    exact RV64.Verify.returns_zeroOverLimit flags ordered selected spent sig pk
      loaded frames env runtime ready stack link off minimal unlock locking constants table
      reader object apart script readable zero heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, minimal, unlock, locking,
    inputs, zero, heap⟩ := coreX
  exact X86.Verify.returns_zeroOverLimit (flags := flags) ordered selected spent sig pk
    ctx warm stack link off minimal unlock locking inputs zero image heap

end Spend

end BtcLean.Impl.ISA
