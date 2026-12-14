import BtcLean.Impl.ISA.X86.EvalNopCount

/-!
  # The OP_NOP dispatch entry in x86-64 EvalScript

  The linked switch uses entry 18 for OP_NOP. Its signed displacement
  resolves to the combined stack limit test.

  Checked claims:
  * Each of the 108 entries supplies a signed displacement from the
    pinned table and preserves the stack, frame and script registers.
  * The active OP_NOP reaches the same stack limit as a push, with
    only the operation count changed in memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh : Word} {n : Nat}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The signed displacement in the linked table is relative to the table itself. -/
def jumpOffset (i : Nat) : Word :=
  let tab := BtcLean.Impl.Btcd.RiscV.Text.text 0#64 coreAMD64EvalDispatch
  ((readLE tab (word (4 * i)) 4).truncate 32).signExtend 64 + 0x45e312

private theorem unbiasIndex (i : Nat) : word (79 + i) + -79 = word i := by
  rw [word, BitVec.ofNat_add, BitVec.add_comm, ← BitVec.add_assoc]
  simp [word]

private theorem scaled (i : Nat) (limit : i ≤ 107) :
    ((word (79 + i) + -79).truncate 32).zeroExtend 64 <<< 2 = word (4 * i) := by
  rw [unbiasIndex]
  simp [word, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft]
  omega

/-- The switch preserves the original opcode register, including
when several opcodes share the same handler body. -/
theorem jumpWithOpcode {i : Nat} (limit : i ≤ 107) (code : Mapped base dispatch m)
    (table : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + word (4 * i)) 4)
    (op : r 6 = word (79 + i)) (target : (base + jumpOffset i).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + jumpOffset i ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 6 = r 6) := by
  x86_block code
  rw [op]
  simp only [zeroAdd]
  rw [ite_eq_right (by rw [unbiasIndex]; simp [word, ← BitVec.toNat_inj]; omega)]
  x86_block code
  simp only [zeroAdd]
  rw [scaled i limit]
  simp only [addZero, ← BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨read, ?_⟩
  rw [dispatch_offset (i := i) table (by decide +kernel) (by change 4 * i + 4 ≤ 432; omega)]
  rw [BitVec.add_comm _ base, BitVec.add_assoc]
  exact ⟨target, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, op⟩

/-- An in-bounds opcode selects its pinned table offset while
preserving the stack, frame and script registers. -/
theorem jumpIndexed {i : Nat} (limit : i ≤ 107) (code : Mapped base dispatch m)
    (table : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + word (4 * i)) 4)
    (op : r 6 = word (79 + i)) (target : (base + jumpOffset i).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + jumpOffset i ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  obtain ⟨ok, t, run, pc, same, tls, rsp, bp, script, _⟩ :=
    jumpWithOpcode (f := f) (fs := fs) limit code table read op target ex
  exact ⟨ok, t, run, pc, same, tls, rsp, bp, script⟩

/-- The linked table takes the active OP_NOP to the stack limit test. -/
theorem jumpNop (code : Mapped base dispatch m)
    (table : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + 72#64) 4)
    (op : r 6 = 97) (target : (base + -456).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -456 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  have off : jumpOffset 18 = -456 := by decide +kernel
  rw [← off] at target ⊢
  exact jumpIndexed (i := 18) (by decide) code table read op target ex

/-- An active OP_NOP with room in the count reaches the combined
limit test with the updated count and the same frame and script. -/
theorem dispatchNop (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = 97)
    (item : Core.Output.Header m (sp + 288#64) 0 0 0)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 72#64) 4) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 638 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = regs 12) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520 := by
    have last := item.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
    rw [item.1, last]
    decide
  obtain ⟨initial, ⟨pc, rs, fl, mem, seg⟩, run, addr, opcode, tls, out, charged, cur, fp,
      script⟩ := countNop (f := f) (fs := fs) code bp frame.access frame.write success version
        active size op count bound ex
  dsimp only at addr opcode tls out charged cur fp script
  subst pc mem seg
  have fits' : 1094 + 1174 ≤ coreAMD64EvalScript.size := by decide +kernel
  have switch := region_mapped (preserve run frame.image frame.exec) 1094 1174
  have fetch := region_span frame.exec fits'
  rw [← dispatch_eq] at switch fetch
  have target : base + 1094#64 + -456 = base + 638 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨_, t, path, dest, same, thread, top', bp', obj⟩ :=
    jumpNop (f := fl) (fs := fs) switch (table.afterStore 4 _ (safe.storeField 100 4
      (by decide))) read opcode (by rw [target]; exact (ex.2 638 (by decide +kernel)).1) fetch
  rw [addZero] at path
  exact ⟨initial, t, run.trans path, dest.trans target, thread, same, same.symm ▸ charged,
    top'.trans (cur.trans top), bp'.trans (fp.trans bp), obj.trans script⟩

end BtcLean.Impl.ISA.X86.Eval
