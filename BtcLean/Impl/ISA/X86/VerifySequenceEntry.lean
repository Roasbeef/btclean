import BtcLean.Impl.ISA.X86.VerifyPushEntry

/-!
  # Entering the x86-64 locking interpreter for a push sequence

  The checked verifier first runs the empty unlocking script. At
  the locking call the represented script, empty main stack and
  preserved caller frame supply the interpreter's entry conditions.

  Checked claims:
  * The mapped call passes the actual locking bytes and return address.
  * The live script object remains separate from the writable vector header.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

variable {bias data stop move : Word} {tokens : List Script.Token}
  {op : UInt8} {tail : List UInt8} {flags : Script.Flags} {wit : List (List UInt8)} {u : State}

/-- The verifier reaches its second interpreter call with the
original locking script, an empty stack and minimal-push policy
disabled. This prefix needs no allocation responses. -/
theorem reachSequence
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (off : r 1 &&& 32 = 0) (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (suffix : Suffix p live remaining m bias sp low fs r flags wit) :
    let base := bias + coreAMD64VerifyScriptBase
    let eval := bias + coreAMD64EvalScriptBase
    ∃ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧ LockingCall base sp fs canary r m s ∧
      Eval.Program p s.mem eval sp fs (r 9) canary (base + 523) s.regs data stop bytes ∧
      Eval.Payload.Inputs p live s.mem s.regs eval sp low fs (r 9) canary data bytes.length ∧
      Output.Header s.mem (s.regs 7) 0 0 0 ∧ Eval.Outside (r 9) (s.regs 9) (s.regs 7) 24 ∧
      Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 ∧
      (s.regs 2).truncate 32 &&& 64 = 0 ∧ (⟨eval, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  obtain ⟨prog, env, empty, apart, policy, entry⟩ :=
    (suffix.copyInputs copy image).pushInputs ctx minimal locking span gap read reader path start
  refine ⟨s, path, start, prog, env, empty, apart, ?_, policy, entry⟩
  rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
  exact ⟨suffix.script.1, suffix.script.2, locking.object.1.storeField 1984 24 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify
