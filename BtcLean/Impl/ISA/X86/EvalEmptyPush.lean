import BtcLean.Impl.ISA.X86.EvalEmptyFull

/-!
  # An empty push passes the x86-64 stack limit after growth

  The interpreter runs from the reader's return address to the increment
  of the opcode position. Growth requires one array allocation and one
  release. No payload is allocated.

  Checked claims:
  * Below 1,000 items the size test selects the ordinary continuation.
  * The entire call path preserves live executable images.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {bias sp low fs canary stack old array buf script : Word}
  {op : UInt8} {d cap : Nat} {s t u : State} {response : State → Option State}

/-- The empty insertion preserves each live executable image. -/
theorem NullVia.mapped {a : Word} {code : Array (BitVec 8)}
    (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (result : FullStack live sp low stack old array buf 0 d cap m u.mem [])
    (image : Mapped a code m) (exec : UserSpan p.executable a code.size)
    (text : Span live a code.size) : Mapped a code u.mem := fun i hi =>
  (result.effects.byte text (textAway env.caller.write exec)
    (textAway env.caller.output.2.2.1 exec) hi).trans (image i hi)

/-- With an empty push and no free slot, the interpreter doubles the
array, appends a null header, releases the prior array and reaches the
position update with the old headers in order. -/
theorem nullPush
    (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word op.toNat) (push : op.toNat ≤ 78)
    (small : d < 1000)
    (runtime : NullService p live response bias low old d
      ⟨bias + coreAMD64EvalScriptBase + 533, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ array u,
      NullVia p live response bias sp low fs stack old array d ⟨base + 533, r, f, m, fs⟩ u ∧
      DataAllocation (beforeMove live old d) p array (48 * d) ∧
      u.pc = base + 723 ∧ u.fsBase = fs ∧ u.regs 4 = sp ∧ u.regs 5 = sp + 1840 ∧
      u.regs 12 = r 12 ∧ FullStack live sp low stack old array buf 0 d cap m u.mem [] := by
  obtain ⟨_, call, enter, site⟩ := env.call (f := f) top bp success version active opcode push
  obtain ⟨setup, item⟩ := env.helper rfl enter site
  obtain ⟨grow, release⟩ := runtime call enter
  obtain ⟨pc, regs, flags, heap, seg⟩ := call
  have loc := site.1
  have thread := site.2.1
  dsimp only at loc thread setup item grow release
  rw [Eval.Copy.copyLocation] at loc
  subst pc seg
  obtain ⟨array, moved, back, via, slots, deleted, before, t, trace, ret, step, post⟩ :=
    StackCopy.returns_nullGrowth (f := flags) setup item grow release
  obtain ⟨v, resume, ready, result⟩ := env.resume active site post
  have image := NullVia.mapped env result env.image env.exec env.text
  obtain ⟨u, tail, target, tls, rsp, rbp, script, same⟩ := ready.check env.depth.2 image env.exec
  rw [ite_eq_right small.ne] at target
  exact ⟨array, u, ⟨_, t, enter, site, ⟨moved, back, before, via, deleted, trace, ret, step⟩,
    resume.trans tail⟩, slots, target, tls, rsp, rbp, script, same.symm ▸ result⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
