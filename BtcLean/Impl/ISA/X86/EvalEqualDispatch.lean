import BtcLean.Impl.ISA.X86.EvalEqualMask
import BtcLean.Impl.ISA.X86.EvalNopDispatch

/-!
  # The charged x86-64 OP_EQUALVERIFY dispatch

  The interpreter charges OP_EQUALVERIFY before reading either
  operand. The mask check and signed jump at table index 57 select
  the shared equality implementation.

  Checked claims:
  * The linked path increments the count from two to three while
    preserving the script, frame and opcode at handler entry.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

/-- OP_EQUALVERIFY enters the shared equality handler at +3342
with opcode 136 still in RSI and only the charge word changed. -/
theorem route {buf limit : Word} (image : Mapped base coreAMD64EvalScript m)
    (ex : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = 136)
    (empty : Output.Header m (sp + 288#64) buf buf limit)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = 2)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (safe : DisjointRead sp 1848 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 228) 4) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = base + 3342 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = 3 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 6 = 136) := by
  have code := region_mapped image 0 2048
  have fetch := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520 := by
    have last := empty.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
    rw [empty.1, last, BitVec.sub_self]
    decide
  obtain ⟨initial, ⟨pc, rs, fl, mem, seg⟩, run, addr, opcode, tls, out, charged, cur, fp,
      script⟩ := chargeCounted (n := 2) (k := 136) (f := f) (fs := fs) code bp access write
        success version size op (by decide) (by decide) count (by decide) fetch
  dsimp only at addr opcode tls out charged cur fp script
  rw [ite_eq_left (by decide)] at addr
  subst pc mem seg
  have current : (readLE (charge m sp) (sp + 112#64) 4).truncate 32 = -1 := by
    simp (disch := decide) only [charge, DisjointRead.read_field, active]
  obtain ⟨_, ⟨pc', rs', fl', mem', seg'⟩, next, dest, argument, thread, same, top, bp', obj⟩ :=
    mask (f := fl) (fs := fs) (preserve run code fetch) fetch (fp.trans bp) opcode
      current access
  dsimp only at dest argument thread same top bp' obj
  subst pc' mem' seg'
  have fits : 1094 + 1174 ≤ coreAMD64EvalScript.size := by decide +kernel
  have switch := region_mapped (preserve run image ex) 1094 1174
  have exec := region_span ex fits
  rw [← dispatch_eq] at switch exec
  have target : base + 1094#64 + jumpOffset 57 = base + 3342 := by
    rw [BitVec.add_assoc]
    congr 1
  obtain ⟨_, t, path, pc, same, thread, stack, frame, source, value⟩ :=
    jumpWithOpcode (i := 57) (f := fl') (fs := fs) (by decide) switch
      (table.afterStore 4 _ (safe.storeField 100 4 (by decide))) read argument
      (by rw [target]; exact (ex.2 3342 (by decide +kernel)).1) exec
  rw [addZero] at path
  exact ⟨initial, t, (run.trans next).trans path, pc.trans target, thread, same,
    same.symm ▸ charged, stack.trans (top.trans cur), frame.trans (bp'.trans fp),
    source.trans (obj.trans script), value.trans argument⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
