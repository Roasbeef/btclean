import BtcLean.Impl.ISA.X86.EvalNopDispatch

/-!
  # The x86-64 Core switch for OP_DUP

  An active OP_DUP increments the operation count before the
  interpreter reads the top stack item. Table entry 39 gives
  the displacement directly from the mapped image.

  Checked claims:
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
      script⟩ := countActive (k := 118) (f := f) (fs := fs) code bp frame.access frame.write
        success version active size op (by decide) (by decide) (by decide) (by decide)
        count bound ex
  dsimp only at addr opcode tls out charged cur fp script
  subst pc mem seg
  have fits' : 1094 + 1174 ≤ coreAMD64EvalScript.size := by decide +kernel
  have switch := region_mapped (preserve run frame.image frame.exec) 1094 1174
  have fetch := region_span frame.exec fits'
  rw [← dispatch_eq] at switch fetch
  have target : base + 1094#64 + jumpOffset 39 = base + 6656 := by
    rw [BitVec.add_assoc, show 1094#64 + jumpOffset 39 = 6656 by decide +kernel]
  obtain ⟨_, t, path, dest, same, thread, top', bp', obj⟩ :=
    jumpIndexed (i := 39) (f := fl) (fs := fs) (by decide) switch
      (table.afterStore 4 _ (safe.storeField 100 4 (by decide))) read opcode
      (by rw [target]; exact (frame.exec.2 6656 (by decide +kernel)).1) fetch
  rw [addZero] at path
  exact ⟨initial, t, run.trans path, dest.trans target, thread, same, same.symm ▸ charged,
    top'.trans (cur.trans top), bp'.trans (fp.trans bp), obj.trans script⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
