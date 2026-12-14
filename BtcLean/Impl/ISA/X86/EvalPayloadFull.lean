import BtcLean.Impl.ISA.X86.EvalPayloadFullResume

/-!
  # A nonempty push into a full x86-64 interpreter stack

  At the return from the token reader the full stack selects the linked
  insertion helper. Its growth path rejoins the same stack-size test as
  the spare-capacity path, with the script pointer and reader preserved.

  Checked claims:
  * The checked call and return append one payload and relocate the old items.
  * The limit test advances through depth 1000 and detects depth 1001.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

/-- The complete path from a successful read through the call, growth,
release and checked RET resumes the interpreter before the depth test. -/
def FullVia (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old array buf ptr : Word) (d n : Nat) (s u : State) : Prop :=
  ∃ call back, CheckedTrace p s call ∧
    AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack (s.regs 12)
      (spareSlot old d) s.mem call ∧
    FullCalls p live response bias fn low old array buf ptr d n call back ∧
    CheckedTrace p back u

/-- With a legal nonempty push and no free slot, the post-read interpreter
doubles the array, appends the current payload, releases the prior array
and reaches the combined stack-size check with the old headers in order. -/
theorem fullPush
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap token.data)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (runtime : FullRuntime p live response bias fn sp low fs stack old buf d token.data.length
      ⟨bias + coreAMD64EvalScriptBase + 533, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array ptr u,
      FullVia p live response bias fn sp low fs stack old array buf ptr d token.data.length
        ⟨base + 533, r, f, m, fs⟩ u ∧
      DataAllocation (beforeMove live old d) p array (48 * d) ∧
      DataAllocation (bothArrays live old array d) p ptr token.data.length ∧
      Span (fun x => ¬afterMove live array ptr d token.data.length x) old (24 * d) ∧
      SpareReady base sp fs (r 12) d u ∧
      FullStack live sp low stack old array buf ptr d cap m u.mem token.data := by
  obtain ⟨_, call, enter, site⟩ := env.call (f := f) top bp success version active opcode parse
  obtain ⟨array, ptr, back, run, block, payload, free, post⟩ :=
    env.insert runtime rfl enter site
  obtain ⟨u, resume, ready, result⟩ := env.resume active site post
  exact ⟨array, ptr, u, ⟨call, back, enter, site, run, resume⟩,
    block, payload, free, ready, result⟩

/-- The checked size test after growth selects the overflow path for the
1001st item, and otherwise reaches the opcode-position increment. -/
theorem fullLimit {script : Word}
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (ready : SpareReady (bias + coreAMD64EvalScriptBase) sp fs script d t)
    (result : FullStack live sp low stack old array buf ptr d cap m t.mem bytes) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ u, CheckedTrace p t u ∧ u.pc = (if d = 1000 then base + 8016 else base + 723) ∧
      u.fsBase = fs ∧ u.regs 4 = sp ∧ u.regs 5 = sp + 1840 ∧ u.regs 12 = script ∧
      u.mem = t.mem ∧ FullStack live sp low stack old array buf ptr d cap m u.mem bytes := by
  have image := result.effects.mapped env env.image env.exec env.text
  obtain ⟨u, tail, site, seg, top, bp, scriptAt, same⟩ :=
    ready.check env.depth.2 image env.exec
  exact ⟨u, tail, site, seg, top, bp, scriptAt, same, same.symm ▸ result⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
