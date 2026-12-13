import BtcLean.Impl.ISA.RV64.NumberPayload
import BtcLean.Impl.ISA.RV64.GetOpRuntime

/-!
  # The RV64 serializer return for positive small integers

  The pinned serializer makes a single operator new request. Its
  response provides writable storage and preserves live bytes. The
  linked continuation produces the encoding and restores the caller.

  Checked claims:
  * The allocation call targets the mapped symbol at the same load bias.
  * Given a successful allocation, each input from 1 through 16 returns
    a vector holding the bytes of ScriptNum.encode with capacity one.
  * Checked execution preserves the live caller bytes outside the
    output header and the 144-byte frame.
-/

namespace BtcLean.Impl.ISA.RV64.Number

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {r regs : Nat → Word} {m heap out : Memory} {base sp guard canary buf : Word}

/-- The caller supplies the mapped functions, stack space, initialized guard
and a separate vector header. The live set identifies bytes that operator
new must preserve, including the serializer frame. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary : Word) : Prop where
  /-- The serializer is mapped outside the private frame. -/
  code : Heap.Image live sp 144 m base coreRV64ScriptNum
  /-- The checked call destination contains the pinned operator new. -/
  alloc : Heap.Image live sp 144 m (base + 0x20f8ca) coreRV64OperatorNew
  /-- Fetches are permitted throughout the serializer. -/
  exec : TextAccess p base coreRV64ScriptNum.size
  /-- The allocator entry is executable. -/
  entry : TextAccess p (base + 0x20f8ca) coreRV64OperatorNew.size
  /-- The caller reserves the serializer frame immediately below its stack pointer. -/
  stack : r 2 = sp + 144
  /-- The stack remains ABI aligned at the nested call. -/
  aligned : sp.toNat % 16 = 0
  /-- The return address has a clear low bit. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The caller reserves the frame across allocation. -/
  frame : Span live sp 144
  /-- The frame admits all register reloads. -/
  read : Span p.readable sp 144
  /-- The frame admits all spills. -/
  write : Span p.writable sp 144
  /-- The relocated pointer to the guard can be read after the first save. -/
  cell : DataAccess p.readable (base + 0x6bbc54#64) 8 ∧
    readLE m (base + 0x6bbc54#64) 8 = guard ∧ DisjointRead sp 144 (base + 0x6bbc54#64) 8
  /-- The guard is live, readable and outside both write areas. -/
  key : Span live guard 8 ∧ DataAccess p.readable guard 8 ∧ readLE m guard 8 = canary ∧
    DisjointRead sp 144 guard 8 ∧ DisjointRead (r 10) 24 guard 8
  /-- The destination is a writable header in the caller's live storage. -/
  output : Span live (r 10) 24 ∧ Span p.writable (r 10) 24 ∧ (r 10).toNat % 8 = 0 ∧
    DisjointRead (r 10) 24 sp 144 ∧ DisjointRead (r 10) 24 base coreRV64ScriptNum.size

/-- The linked relative address reaches operator new at the serializer's bias. -/
theorem new_address (bias : Word) :
    bias + coreRV64ScriptNumBase + 0x20f8ca = bias + coreRV64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- After the prologue only the scratch vector and output header may change
among the bytes that were live before allocation. -/
def Preserved (live : Word → Prop) (sp vec : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead sp 24 a n → DisjointRead vec 24 a n →
    readLE out a n = readLE m a n

private theorem Saved.after (saved : Saved m sp canary r)
    (frame : Span live sp 144) (apart : DisjointRead (r 10) 24 sp 144)
    (keep : Preserved live sp (r 10) m out) : Saved out sp canary r := by
  have same (off : Word) (lo : 24 ≤ off.toNat) (hi : off.toNat + 8 ≤ 144) :
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
    apply keep
    · simpa using frame.field off.toNat 8 hi
    · intro i h
      rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
        BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simpa using apart.field off.toNat 8 hi
  simp (disch := decide) only [Saved, same]
  exact saved

/-- The new byte is aligned, readable, writable and disjoint from all live data. -/
def Allocation (live : Word → Prop) (p : Permissions) (ptr : Word) : Prop :=
  Heap.Fresh live p.readable p.writable 0 0 ptr 1

/-- On a reached one-byte request at the mapped operator new entry, the
runtime returns fresh storage at a0, resumes at the link and preserves
the ABI registers and live bytes. The allocated contents are unrestricted. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (entry : State) : Prop :=
  ∀ s, CheckedTrace p entry s → s.pc = base + 0x20f8ca →
    Text.Mapped s.pc coreRV64OperatorNew s.mem → TextAccess p s.pc coreRV64OperatorNew.size →
    s.regs 2 = sp → sp.toNat % 16 = 0 → s.regs 1 = base + 192 → s.regs 10 = 1 →
    ∃ t, response s = some t ∧ GetOp.Resumes live s t ∧ Allocation live p (t.regs 10)

/-- The caller receives the output header and an owned one-byte allocation
containing the encoding. The caller's remaining live data are intact. -/
def Returned (live : Word → Prop) (p : Permissions) (r : Nat → Word) (sp : Word)
    (m : Memory) (n : Nat) (buf : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = r 10 ∧
  Allocation live p buf ∧ Output.Holds t.mem (r 10) buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∀ a j, Span live a j → DisjointRead sp 144 a j → DisjointRead (r 10) 24 a j →
    readLE t.mem a j = readLE m a j

private theorem finish {n : Nat} (pos : 0 < n) (bound : n ≤ 16)
    (num : r 11 = BitVec.ofNat 64 n) (env : Inputs p live m r base sp guard canary)
    (startFrame : Framed m heap sp 144) (saved : Saved heap sp canary r)
    (kept : Heap.Preserved live sp 24 heap out)
    (across : Across sp guard r regs) (fresh : Allocation live p (regs 10)) :
    Returns p ⟨base + 192, regs, out⟩ (Returned live p r sp m n (regs 10)) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have mapped := kept.mapped env.code.span
    (fun i hi => le_trans (by decide : 24 ≤ 144) (env.code.apart i hi))
    (startFrame.mapped env.code.apart env.code.mapped)
  obtain ⟨header, output, align, sep, code⟩ := env.output
  obtain ⟨key, valid, val, gap, distinct⟩ := env.key
  obtain ⟨⟨pc, rs, mem⟩, run, dest, ready, holds, tmp, writes, installed⟩ :=
    encoded pos bound num mapped env.code.apart env.write aligned across rfl
      ⟨Nat.mod_one _, fresh.2.1⟩ ⟨Nat.mod_one _, fresh.1.2.1⟩
      (fresh.1.apart env.frame) (fresh.1.apart header) code output align env.exec
  dsimp only at dest ready holds installed
  subst pc mem
  have preserve : Preserved live sp (r 10) heap (Output.install tmp (r 10) (regs 10) 1) := by
    intro a j region outside beyond
    rw [Output.install_frame _ _ _ _ _ _ beyond, writes _ _ outside,
      (Heap.Fresh.apart fresh region).read_store, kept _ _ region outside]
  have finalGuard := (preserve _ _ key
    (fun i hi => le_trans (by decide : 24 ≤ 144) (gap i hi)) distinct).trans
    ((startFrame _ _ gap).trans val)
  obtain ⟨top, gp, tp, vec, ptr, _⟩ := ready
  apply Returns.prepend run
  obtain ⟨before, after, path, ret, last, link, restored, result, same⟩ :=
    cleanup (run.mapped mapped env.exec.2) env.read aligned env.stack env.link valid finalGuard
      (saved.after env.frame sep preserve) top gp tp vec ptr env.exec
  refine ⟨before, after, path, ret, last, link, restored, result, fresh, ?_, ?_⟩
  · rw [same]
    exact holds
  · intro a j range safe apart
    rw [same]
    exact (preserve _ _ range
      (fun i hi => le_trans (by decide : 24 ≤ 144) (safe i hi)) apart).trans
      (startFrame _ _ safe)

private theorem Across.after {s t : State} (prior : Across sp guard r s.regs)
    (resumed : GetOp.Resumes live s t) : Across sp guard r t.regs := by
  obtain ⟨_, keep, _⟩ := resumed
  simp (disch := decide) only [Across, keep]
  exact prior

/-- For an argument from one through 16 the linked serializer makes a
single one-byte request. After the successful response it retires a
return to its caller with the exact ScriptNum vector and restored frame. -/
theorem returns_small {n : Nat} (pos : 0 < n) (bound : n ≤ 16)
    (num : r 11 = BitVec.ofNat 64 n) (env : Inputs p live m r base sp guard canary)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ s t, CheckedTrace p ⟨base, r, m⟩ s ∧
      s.pc = base + 0x20f8ca ∧ Text.Mapped s.pc coreRV64OperatorNew s.mem ∧
      TextAccess p s.pc coreRV64OperatorNew.size ∧ s.regs 2 = sp ∧
      s.regs 1 = base + 192 ∧ s.regs 10 = 1 ∧
      response s = some t ∧ GetOp.Resumes live s t ∧
      Returns p t (Returned live p r sp m n (t.regs 10)) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  have nz : r 11 ≠ 0 := by
    rw [num]
    interval_cases n <;> decide
  obtain ⟨cell, ptr, cellSafe⟩ := env.cell
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨⟨pc, rs, mem⟩, entry, dest, pending, frame, saved⟩ :=
    start env.code.mapped env.code.apart env.write aligned env.stack nz
      cell ptr cellSafe valid value guardSafe env.exec
  dsimp only at dest pending frame saved
  subst pc
  obtain ⟨s, call, target, link, size, across, scratch⟩ :=
    request bound num (entry.mapped env.code.mapped env.exec.2) env.code.apart
      env.write aligned pending env.exec
  have path : CheckedTrace p ⟨base, r, m⟩ s := entry.trans call
  have image : Text.Mapped s.pc coreRV64OperatorNew s.mem := by
    rw [target]
    exact path.mapped env.alloc.mapped env.entry.2
  have readable : TextAccess p s.pc coreRV64OperatorNew.size := target.symm ▸ env.entry
  obtain ⟨t, reply, resume, fresh⟩ :=
    runtime s path target image readable across.1 env.aligned link size
  refine ⟨s, t, path, target, image, readable, across.1, link, size, reply, resume, ?_⟩
  have held := Across.after across resume
  have keep := (Heap.of_framed (live := live) scratch).respond resume.2.2
  have back := resume.1.trans link
  obtain ⟨pc, regs, out⟩ := t
  dsimp only at back held keep fresh ⊢
  subst pc
  exact finish pos bound num env frame saved keep held fresh

end BtcLean.Impl.ISA.RV64.Number
