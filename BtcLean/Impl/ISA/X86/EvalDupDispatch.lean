import BtcLean.Impl.ISA.X86.EvalNopDispatch

/-!
  # The x86-64 Core switch for OP_DUP

  An active OP_DUP increments the operation count before the
  interpreter reads the top stack item. Table entry 39 gives
  the displacement directly from the mapped image.

  Checked claims:
  * A counted opcode with an empty reader follows its signed table entry.
  * A successful OP_DUP read with room in the counter reaches
    offset 6656 with only the counter changed in memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base fs sp err ret : Word} {n : Nat}

/-- A counted opcode with a zero-length reader advances the counter and
reaches its checked table target with the three live registers. -/
theorem routeWithReader {i off : Nat} {buf endAt : Word}
    (limit : i ≤ 107) (lo : 97 ≤ 79 + i) (mask : 79 + i < 126 ∨ 153 < 79 + i)
    (sep : 79 + i ≠ 171) (offset : 1094#64 + jumpOffset i = word off)
    (inside : off < coreAMD64EvalScript.size)
    (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = word (79 + i))
    (item : Core.Output.Header m (sp + 288#64) buf buf endAt)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + word (4 * i)) 4) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + word off ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = regs 12 ∧
      t.regs 6 = word (79 + i)) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have ex := region_span exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520 := by
    have last := item.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
    rw [item.1, last, BitVec.sub_self]
    decide
  obtain ⟨initial, ⟨pc, rs, fl, mem, seg⟩, run, addr, opcode, tls, out, charged, cur, fp,
      script⟩ := countActive (k := 79 + i) (f := f) (fs := fs) code bp access write
        success version active size op lo (by omega) mask sep
        count bound ex
  dsimp only at addr opcode tls out charged cur fp script
  subst pc mem seg
  have fits' : 1094 + 1174 ≤ coreAMD64EvalScript.size := by decide +kernel
  have switch := region_mapped (preserve run image exec) 1094 1174
  have fetch := region_span exec fits'
  rw [← dispatch_eq] at switch fetch
  have target : base + 1094#64 + jumpOffset i = base + word off := by
    rw [BitVec.add_assoc, offset]
  obtain ⟨_, t, path, dest, same, thread, top', bp', obj, kept⟩ :=
    jumpWithOpcode (i := i) (f := fl) (fs := fs) limit switch
      (table.afterStore 4 _ (safe.storeField 100 4 (by decide))) read opcode
      (by rw [target]; exact (exec.2 off inside).1) fetch
  rw [addZero] at path
  exact ⟨initial, t, run.trans path, dest.trans target, thread, same, same.symm ▸ charged,
    top'.trans (cur.trans top), bp'.trans (fp.trans bp), obj.trans script, kept.trans opcode⟩

/-- A counted opcode with a nil reader advances the counter and
reaches its checked table target with the three live registers. -/
theorem routeBy {i off : Nat}
    (limit : i ≤ 107) (lo : 97 ≤ 79 + i) (mask : 79 + i < 126 ∨ 153 < 79 + i)
    (sep : 79 + i ≠ 171) (offset : 1094#64 + jumpOffset i = word off)
    (inside : off < coreAMD64EvalScript.size)
    (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = word (79 + i))
    (item : Core.Output.Header m (sp + 288#64) 0 0 0)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + word (4 * i)) 4) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + word off ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = regs 12 ∧
      t.regs 6 = word (79 + i)) := by
  exact routeWithReader limit lo mask sep offset inside frame.image frame.exec frame.access
    frame.write top bp success version active op item count bound table safe read

/-- The checked operation count and dispatch lead to the actual
OP_DUP handler and retain the frame and script registers. -/
theorem route (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = 118)
    (item : Core.Output.Header m (sp + 288#64) 0 0 0)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 156#64) 4) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 6656 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = regs 12) := by
  obtain ⟨ok, t, run, addr, tls, out, charged, rsp, fp, script, _⟩ :=
    routeBy (f := f) (i := 39) (off := 6656) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      frame top bp success version active op item count bound table safe read
  exact ⟨ok, t, run, addr, tls, out, charged, rsp, fp, script⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
