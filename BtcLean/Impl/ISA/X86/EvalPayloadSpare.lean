import BtcLean.Impl.ISA.X86.EvalPayloadSparePlace

/-!
  # A nonempty push with room in the x86-64 interpreter stack

  The caller is at the linked return from a successful token read.
  The stack has an unused 24-byte slot. Only the payload requires a
  fresh allocation, and a bulk copy uses the resolved memmove import.

  Checked claims:
  * The push publishes the new top and preserves the old headers, script
    pointer, reader and live caller fields outside the link and spill.
  * The combined test reaches the opcode-position update through item
    1000 and selects the excess-depth branch for item 1001.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackCopy (DataAllocation)
open Numeric (handler)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp fs buf ptr array stack limit a : Word} {op : UInt8}
  {tail rest bytes : List UInt8} {token : Script.Token} {d count cap n : Nat} {t u : State}
  {response : State → Option State}

/-- A successfully read nonempty push within the element limit takes
the data handler with the frame and script pointer intact. -/
theorem SpareInputs.dispatch (env : SpareInputs p live m bias sp stack array buf d count cap
    token.data) (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest)) :
    ∃ regs flags, CheckedTrace p ⟨bias + coreAMD64EvalScriptBase + 533, r, f, m, fs⟩
      ⟨spareBase bias + 627, regs, flags, m, fs⟩ ∧
      regs 4 = sp ∧ regs 5 = sp + 1840 ∧ regs 12 = r 12 := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped env.image 0 2048
  have ex := region_span env.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have bound := push parse env.size.1
  have size := env.size.2.1
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, branch, dest, _, tls, same, keep⟩ :=
    afterRead (n := token.opcode.toNat) (fs := fs) (f := f) code bp env.frame.1 success
      version active (by rw [lengthAt env.reader (by omega)]; exact size) opcode (by omega) ex
  dsimp only at dest tls same keep
  rw [ite_eq_right (by omega), show bias + coreAMD64EvalScriptBase + 1721 =
    spareBase bias + 627 by
      rw [spareBase, BitVec.add_assoc (bias + coreAMD64EvalScriptBase)]
      rfl] at dest
  subst pc seg mem
  exact ⟨rs, flags, branch,
    (keep 4 (by decide) (by decide) (by decide)).trans top,
    (keep 5 (by decide) (by decide) (by decide)).trans bp,
    keep 12 (by decide) (by decide) (by decide)⟩

/-- From the post-read state, a nonempty push into a stack with room
reaches the combined depth test with a fresh copy of the reader bytes.
It consumes one allocator reply and uses memmove exactly for bulk copies. -/
theorem sparePush (env : SpareInputs p live m bias sp stack array buf d count cap token.data)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (runtime : SpareRuntime p live response bias fn sp array count token.data.length m
      ⟨bias + coreAMD64EvalScriptBase + 533, r, f, m, fs⟩) :
    let base := bias + coreAMD64EvalScriptBase
    let owned := spareLive live array count
    ∃ ptr t,
      SpareCalls p owned response bias fn sp buf ptr token.data.length ⟨base + 533, r, f, m, fs⟩ t ∧
      DataAllocation owned p ptr token.data.length ∧
      SpareReady base sp fs (r 12) d t ∧
      SpareStack live sp stack array buf ptr d count cap m t.mem token.data := by
  obtain ⟨rs, flags, path, rsp, frame, reg⟩ :=
    env.dispatch (fs := fs) (f := f) top bp success version active opcode parse
  obtain ⟨ptr, copied, run, alloc, filled⟩ := spareFill env runtime rfl rsp frame path
  obtain ⟨t, checked, ready, result⟩ := sparePlace env run rfl alloc filled
  rw [reg] at ready
  exact ⟨ptr, t, run.append checked, alloc, ready, result⟩

/-- The stack-size test takes the overflow branch exactly when the old
depth was 1000. Neither branch modifies memory or the script register. -/
theorem SpareReady.check {script : Word} (ready : SpareReady base sp fs script d t)
    (small : d ≤ 1000) (earlier : Mapped base coreAMD64EvalScript t.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size) :
    ∃ u, CheckedTrace p t u ∧ u.pc = (if d = 1000 then base + 8016 else base + 723) ∧
      u.fsBase = fs ∧ u.regs 4 = sp ∧ u.regs 5 = sp + 1840 ∧ u.regs 12 = script ∧
      u.mem = t.mem := by
  obtain ⟨pc, rs, flags, heap, seg⟩ := t
  obtain ⟨atTest, tls, top, bp, depth, last, first, obj⟩ := ready
  dsimp only at atTest tls top bp depth last first obj
  subst pc seg
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped earlier 0 2048
  have ex := region_span exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  dsimp only at code ⊢
  by_cases full : d = 1000
  · subst d
    have target := (exec.2 8016 (by decide +kernel)).1
    have overflow : CheckedArrives p
        ⟨base + 684, rs, flags, heap, fs⟩ (fun u =>
        u.pc = base + 8016 ∧ u.fsBase = fs ∧ u.mem = heap ∧
        u.regs 4 = sp ∧ u.regs 5 = sp + 1840 ∧ u.regs 12 = script) := by
      x86_block code
      rw [last, first, depth, ite_eq_left (by decide)]
      exact ⟨target, _, .refl, rfl, rfl, rfl, top, bp, obj⟩
    obtain ⟨_, u, trace, site, tls, same, rsp, frame, script⟩ := overflow
    exact ⟨u, trace, site, tls, rsp, frame, script, same⟩
  · have fitsDepth : d + 1 ≤ 1000 := by omega
    obtain ⟨_, u, trace, site, tls, same, rsp, frame, script⟩ :=
      Eval.Copy.copyLimitBounded (f := flags) (fs := fs) code top bp depth fitsDepth last first ex
    rw [ite_eq_right full]
    exact ⟨u, trace, site, tls, rsp, frame, script.trans obj, same⟩

/-- The checked depth test selects the stack-overflow path only for the
1001st item and otherwise reaches the opcode-position increment. -/
theorem spareLimit (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (path : SpareCalls p (spareLive live array count) response bias fn sp buf ptr bytes.length
      ⟨bias + coreAMD64EvalScriptBase + 533, r, f, m, fs⟩ t)
    (ready : SpareReady (bias + coreAMD64EvalScriptBase) sp fs (r 12) d t)
    (result : SpareStack live sp stack array buf ptr d count cap m t.mem bytes) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ u, CheckedTrace p t u ∧ u.pc = (if d = 1000 then base + 8016 else base + 723) ∧
      u.fsBase = fs ∧ u.regs 4 = sp ∧ u.regs 5 = sp + 1840 ∧ u.regs 12 = r 12 ∧
      u.mem = t.mem ∧ SpareStack live sp stack array buf ptr d count cap m u.mem bytes := by
  have earlier := path.mapped env.image env.exec (env.text.mono (fun _ h => .inl h))
  obtain ⟨u, tail, site, seg, top, bp, script, same⟩ :=
    ready.check env.depth.2 earlier env.exec
  exact ⟨u, tail, site, seg, top, bp, script, same, same.symm ▸ result⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
