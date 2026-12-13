import BtcLean.Impl.ISA.RV64.EngineResult
import BtcLean.Impl.ISA.X86.EngineResult
import BtcLean.Impl.ISA.RV64.VerifyEmpty
import BtcLean.Impl.ISA.X86.VerifyEmpty

/-!
  # Four linked verdicts on a selected input with two empty scripts

  The two btcd constructors return errors before Execute. Both Core
  verifiers evaluate two empty programs, then reject the empty stack.
  The four entry states may have different address spaces and ABIs.
  They share the ordered coins, transaction and selected input.

  Checked claims:
  * All four executions reach a checked return with the same false
    verdict as scriptCheck, subject to the individual entry conditions,
    two Go conversion contracts and the RV64 Core memset contract.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess TextAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (State)

/-- The RV64 constructor receives a valid index, empty scripts,
sufficient stack, mapped conversion helper and a copying runtime. -/
def EmptyEntry (p : Permissions) (s : State) (sp : Word) (protect : Word → Prop)
    (respond : State → Option State) (i count : Nat) : Prop :=
  s.pc = btcdRV64NewEngineBase ∧
  Mapped btcdRV64NewEngineBase btcdRV64NewEngine s.mem ∧
  TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size ∧
  DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size ∧
  Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline s.mem ∧
  TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size ∧
  DisjointRead sp 296 btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size ∧
  Span p.writable sp 296 ∧ sp.toNat % 8 = 0 ∧
  Nonempty (Spend.Entry (DataAccess p.readable) s.mem sp (s.regs 13) (s.regs 14) i count 0) ∧
  s.regs 11 = 0 ∧ s.regs 2 = sp + 200 ∧ DataAccess p.readable (s.regs 27 + 16) 8 ∧
  (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 128).toNat ∧
  Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem ∧
  DisjointRead sp 296 btcdRV64ConvTBase btcdRV64ConvT.size ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab s.mem ∧
  DisjointRead sp 296 btcdRV64ErrorITabBase btcdRV64ErrorITab.size ∧
  Span p.readable (sp + 136) 24 ∧ s.regs 1 &&& ~~~1 = s.regs 1 ∧ DataAccess p.readable sp 8 ∧
  Span protect btcdRV64NewEngineBase btcdRV64NewEngine.size ∧
  Span protect btcdRV64ErrorITabBase btcdRV64ErrorITab.size ∧
  Span protect sp 8 ∧ Runtime p respond protect s

/-- The checked constructor reaches the mapped conversion, receives
one response and returns an error that determines the spend verdict. -/
def EmptyRun (p : Permissions) (s : State) (sp : Word) (protect : Word → Prop)
    (respond : State → Option State) (v : Bool) : Prop :=
  ∃ a b, CheckedTrace p s a ∧ a.pc = btcdRV64ConvTBase ∧
    Mapped btcdRV64ConvTBase btcdRV64ConvT a.mem ∧ respond a = some b ∧
    Returns p b (Rejected protect s.mem s.regs sp v)

end RV64.NewEngine

namespace X86.NewEngine

/-- The x86-64 constructor receives a valid index, empty scripts,
sufficient stack, mapped conversion helper and a copying runtime. -/
def EmptyEntry (p : Permissions) (s : State) (sp : Word) (protect : Word → Prop)
    (respond : State → Option State) (i count : Nat) : Prop :=
  s.pc = btcdAMD64NewEngineBase ∧
  Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine s.mem ∧
  UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size ∧
  DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size ∧
  UserSpan p.writable sp 296 ∧
  Nonempty (Spend.Entry (UserSpan p.readable) s.mem sp (s.regs 7) (s.regs 6) i count 0) ∧
  s.regs 3 = 0 ∧ s.regs 4 = sp + 200 ∧ UserSpan p.readable (s.regs 14 + 16) 8 ∧
  (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 136).toNat ∧
  Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem ∧
  DisjointRead sp 296 btcdAMD64ConvTBase btcdAMD64ConvT.size ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab s.mem ∧
  DisjointRead sp 296 btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size ∧
  UserSpan p.readable (sp + 128) 24 ∧ (readLE s.mem (sp + 200) 8).toNat < 2 ^ 47 ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ UserSpan p.readable sp 8 ∧
  UserSpan p.readable (sp + 192) 8 ∧ UserSpan p.readable (sp + 200) 8 ∧
  Span protect btcdAMD64NewEngineBase btcdAMD64NewEngine.size ∧
  Span protect btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size ∧
  Span protect (sp + 192) 16 ∧ Runtime p respond protect s

/-- The checked constructor reaches the mapped conversion, receives
one response and returns an error that determines the spend verdict. -/
def EmptyRun (p : Permissions) (s : State) (sp : Word) (protect : Word → Prop)
    (respond : State → Option State) (v : Bool) : Prop :=
  ∃ a b, CheckedTrace p s a ∧ a.pc = btcdAMD64ConvTBase ∧
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT a.mem ∧ respond a = some b ∧
    Returns p b (Rejected protect s.mem s.regs sp s.fsBase v)

end X86.NewEngine

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)

/-- The RV64 verifier receives two empty scripts with initialized
statics, SIGPUSHONLY off and a resolved library fill contract. -/
def EmptyEntry (p : Permissions) (s : State) (sp fn : Word)
    (response : State → Option State) : Prop :=
  ∃ bias guard canary, s.pc = bias + coreRV64VerifyScriptBase ∧
    Loaded p s.mem bias sp (s.regs 15) fn ∧ Frames p sp ∧
    Environment p s.mem (bias + EvalImages.coreRV64EvalScriptBase) sp (s.regs 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p s.mem bias sp ∧
    s.regs 2 = sp + 720 ∧ s.regs 1 &&& ~~~1 = s.regs 1 ∧ s.regs 13 &&& 32 = 0 ∧
    EmptyScript p s.mem sp (s.regs 15) (s.regs 10) ∧
    EmptyScript p s.mem sp (s.regs 15) (s.regs 11)

/-- The RV64 call performs four ordered fills and returns the specified
verdict in the ABI result register with its caller restored. -/
def EmptyRun (p : Permissions) (s : State) (sp fn : Word)
    (response : State → Option State) (v : Bool) : Prop :=
  ∃ a, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386] s a ∧
    Returns p a (fun t => Rejected sp s.regs s.mem t ∧ (t.regs 10 != 0) = v)

end RV64.Verify

namespace X86.Verify

/-- The x86-64 verifier receives two empty scripts with initialized
statics, SIGPUSHONLY off and a readable return word. -/
def EmptyEntry (p : Permissions) (s : State) (sp ret : Word) : Prop :=
  ∃ bias canary, s.pc = bias + coreAMD64VerifyScriptBase ∧
    Context p s.mem bias sp s.fsBase (s.regs 9) canary ∧ WitnessReady p s.mem bias sp ∧
    s.regs 4 = sp + 2632 ∧ Link p s.mem sp (s.regs 9) ret ∧ s.regs 1 &&& 32 = 0 ∧
    EmptyScript p s.mem sp (s.regs 9) (s.regs 7) ∧
    EmptyScript p s.mem sp (s.regs 9) (s.regs 6)

/-- The x86-64 call returns the specified verdict to the saved link
with its caller restored and no external transition. -/
def EmptyRun (p : Permissions) (s : State) (sp ret : Word) (v : Bool) : Prop :=
  Returns p s (fun t => Rejected s.regs s.mem sp s.fsBase ret t ∧ (t.regs 0 != 0) = v)

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For any selected input with empty scriptSig and spent scriptPubKey,
the four linked executions all return the same false verdict as scriptCheck.
The result retains each target's checked return, runtime transitions,
register guarantees and frame conditions. -/
theorem agree_empty {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [])
    {pr px cr cx : Permissions} {gr vr : RiscV.State} {gx vx : X86.State}
    {grsp gxsp vrsp vxsp fn ret : Word} {keepR keepX : Word → Prop}
    {boxR fill : RiscV.State → Option RiscV.State} {boxX : X86.State → Option X86.State}
    (goR : RV64.NewEngine.EmptyEntry pr gr grsp keepR boxR i tx.body.inputs.val.length)
    (goX : X86.NewEngine.EmptyEntry px gx gxsp keepX boxX i tx.body.inputs.val.length)
    (coreR : RV64.Verify.EmptyEntry cr vr vrsp fn fill)
    (coreX : X86.Verify.EmptyEntry cx vx vxsp ret) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.NewEngine.EmptyRun pr gr grsp keepR boxR verdict ∧
      X86.NewEngine.EmptyRun px gx gxsp keepX boxX verdict ∧
      RV64.Verify.EmptyRun cr vr vrsp fn fill verdict ∧
      X86.Verify.EmptyRun cx vx vxsp ret verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_empty flags ordered selected spent sig pk, ?_, ?_, ?_, ?_⟩
  · obtain ⟨pc, regs, mem⟩ := gr
    obtain ⟨rfl, text, ex, safe, jump, jumpEx, jumpSafe, write, align, ⟨args⟩, len,
      stack, guard, room, box, boxSafe, table, tableSafe, read, even, link, code, itab,
      caller, runtime⟩ := goR
    exact RV64.NewEngine.returns_empty ordered selected spent sig pk text ex safe jump
      jumpEx jumpSafe write align args len stack guard room box boxSafe table tableSafe
      read even link code itab caller runtime
  · obtain ⟨pc, regs, fl, mem, fs⟩ := gx
    obtain ⟨rfl, text, ex, safe, write, ⟨args⟩, len, stack, guard, room, box, boxSafe,
      table, tableSafe, read, canon, lo, hi, slot, saved, link, code, itab,
      caller, runtime⟩ := goX
    exact X86.NewEngine.returns_empty ordered selected spent sig pk text ex safe write
      args len stack guard room box boxSafe table tableSafe read canon lo hi slot saved link
      code itab caller runtime
  · obtain ⟨pc, regs, mem⟩ := vr
    obtain ⟨bias, guard, canary, rfl, loaded, frames, env, runtime, witness, stack, link,
      off, a, b⟩ := coreR
    exact RV64.Verify.returns_empty ordered selected spent sig pk loaded frames env runtime
      witness stack link off a b
  · obtain ⟨pc, regs, fl, mem, fs⟩ := vx
    obtain ⟨bias, canary, rfl, ctx, warm, stack, link, off, a, b⟩ := coreX
    exact X86.Verify.returns_empty ordered selected spent sig pk ctx warm stack link off a b

end Spend

end BtcLean.Impl.ISA
