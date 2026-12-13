import BtcLean.Impl.ISA.X86.EvalEntry
import BtcLean.Impl.ISA.SpendImages

/-!
  # The four x86-64 EvalScript guard bytes

  On the initialized path four RIP-relative loads and byte tests
  bypass the C++ acquisition helper.

  Checked claims:
  * The four tested bytes are the pinned guard locations.
  * Execution reaches the version check with the frame and live script
    pointer intact and no external call.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err canary : Word}

/-- Relocation adds the same bias to the interpreter and its four guards. -/
theorem guard_locations (bias : Word) :
    let pc := bias + coreAMD64EvalScriptBase
    pc + 0x7a68d8#64 = bias + coreAMD64ZeroGuard ∧
    pc + 0x7a68c8#64 = bias + coreAMD64OneGuard ∧
    pc + 0x7a68a8#64 = bias + coreAMD64FalseGuard ∧
    pc + 0x7a6888#64 = bias + coreAMD64TrueGuard := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A readable, nonzero guard byte above or below the interpreter frame. -/
def Initialized (p : Permissions) (m : Memory) (sp a : Word) : Prop :=
  UserSpan p.readable a 1 ∧ DisjointRead sp 1848 a 1 ∧ (readLE m a 1).truncate 8 ≠ 0

/-- The loaded interpreter text is executable and all four statics
have already been initialized. -/
structure Warm (p : Permissions) (m : Memory) (base sp : Word) : Prop where
  /-- The full interpreter is present at its relocated address. -/
  text : Mapped base coreAMD64EvalScript m
  /-- The user can fetch the entire interpreter. -/
  exec : UserSpan p.executable base coreAMD64EvalScript.size
  /-- The stack avoids the executable image. -/
  safe : DisjointRead sp 1848 base coreAMD64EvalScript.size
  /-- The zero object is initialized. -/
  zero : Initialized p m sp (base + 0x7a68d8#64)
  /-- The one object is initialized. -/
  one : Initialized p m sp (base + 0x7a68c8#64)
  /-- The false vector is initialized. -/
  no : Initialized p m sp (base + 0x7a68a8#64)
  /-- The true vector is initialized. -/
  yes : Initialized p m sp (base + 0x7a6888#64)

private theorem nonzero {v : Word} (h : v.truncate 8 ≠ 0) :
    ((((v.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0) = false := by
  bv_decide

private theorem tests (ready : Warm p m base sp) (mapped : Mapped base part heap)
    (frame : Framed m heap sp 1848) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 85, regs, f, heap, fs⟩ (fun t =>
      t.pc = base + 166 ∧ t.regs 4 = regs 4 ∧ t.regs 5 = regs 5 ∧
      t.regs 12 = regs 12 ∧ t.mem = heap ∧ t.fsBase = fs) := by
  x86_block mapped
  simp only [BitVec.reduceAdd]
  refine ⟨ready.zero.1, ?_⟩
  rw [frame _ _ ready.zero.2.1, nonzero ready.zero.2.2, ite_eq_right (by decide)]
  x86_block mapped
  simp only [BitVec.reduceAdd]
  refine ⟨ready.one.1, ?_⟩
  rw [frame _ _ ready.one.2.1, nonzero ready.one.2.2, ite_eq_right (by decide)]
  x86_block mapped
  simp only [BitVec.reduceAdd]
  refine ⟨ready.no.1, ?_⟩
  rw [frame _ _ ready.no.2.1, nonzero ready.no.2.2, ite_eq_left (by decide)]
  x86_block mapped
  simp only [BitVec.reduceAdd]
  refine ⟨ready.yes.1, ?_⟩
  rw [frame _ _ ready.yes.2.1, nonzero ready.yes.2.2, ite_eq_right (by decide)]
  have bound : 166 < coreAMD64EvalScript.size := by decide +kernel
  exact ⟨(ready.exec.2 166 bound).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked entry and all four initialized guard tests lead to the
version check with the caller's saved state, canary, spills and live
script pointer intact. -/
theorem initialized (ready : Warm p m base sp)
    (write : UserSpan p.writable sp 1848) (stack : r 4 = sp + 1848)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (tls : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 1848 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 166 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 12 = r 6 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1848 ∧
      Saved t.mem sp err canary r) := by
  have fits : 0 + 166 ≤ coreAMD64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 166
  have ex := region_span ready.exec fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero, ← part_eq] at image ex safe
  obtain ⟨canonical, ⟨pc, regs, flags, heap, tlsBase⟩, prologue, dest,
      top, bp, script, seg, frame, saved⟩ :=
    start (f := f) image safe write stack arg slot tls apart value ex
  dsimp only at dest top bp script seg frame saved
  subst pc tlsBase
  obtain ⟨_, t, path, loc, keep, basePtr, argPtr, same, fsEq⟩ :=
    tests (regs := regs) (f := flags) (fs := fs) ready (frame.mapped safe image) frame ex
  refine ⟨canonical, t, prologue.trans path, loc, keep.trans top, basePtr.trans bp,
    argPtr.trans script, fsEq, ?_⟩
  rw [same]
  exact ⟨frame, saved⟩

end BtcLean.Impl.ISA.X86.Eval
