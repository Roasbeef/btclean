import BtcLean.Impl.ISA.X86.EvalNopLoop

/-!
  # The initial OP_0 before x86-64 OP_NOPs

  OP_0 leaves the reader data vector unallocated. Its insertion
  allocates the first stack element. The linked copy continuation
  checks the combined depth and joins the interpreter loop.

  Checked claims:
  * At the position update the original script pointer, saved
    references, count zero and nil stack element are available.
  * The checked trace has exactly one external allocation of 24 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)

/-- With one inserted item and an empty alternate stack, the linked
copy continuation passes the limit test for any reader buffer. -/
theorem copiedAt (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (saved : regs 3 = stack)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1) :
    CheckedArrives p ⟨base + 1094 + 1017, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 723 ∧ t.fsBase = fs ∧ Live sp (regs 12) t.regs ∧ t.mem = m) := by
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 1094 1190
  have ex := region_span exec fits
  rw [← handler_eq] at code ex
  have offset : base + BitVec.ofNat 64 1094 + -410 = base + 684 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨initial, ⟨pc, rs, flags, mem, seg⟩, path, dest, tls, same, cur, fp, one, last, first,
      script⟩ :=
    copiedWithScript (f := f) (fs := fs) code top bp saved access write
      active
      alt last read header
      (by rw [offset]; exact (exec.2 684 (by decide +kernel)).1) ex
  dsimp only at dest tls same cur fp one last first script
  rw [offset] at dest
  subst pc seg mem
  have fits' : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have next := region_mapped image 0 2048
  have fetch := region_span exec fits'
  rw [BitVec.add_zero, ← body_eq] at next fetch
  obtain ⟨_, t, run, dest, tls, same, top', bp', obj⟩ :=
    copyLimitWithScript (fs := fs) (f := flags) next cur fp one last first fetch
  exact ⟨initial, t, path.trans run, dest, tls, ⟨top', bp', obj.trans script⟩, same⟩

/-- The copy continuation returns to the position update with the
interpreter frame, script object and memory unchanged. -/
theorem copiedToLoop (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (saved : regs 3 = stack)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1) :
    CheckedArrives p ⟨base + 1094 + 1017, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 723 ∧ t.fsBase = fs ∧ Live sp (regs 12) t.regs ∧ t.mem = m) := by
  exact copiedAt frame.image frame.exec frame.access frame.write frame.alt frame.last top bp
    saved read header active

/-- The first push in a bounded OP_0 program reaches the position
update with count zero, the cursor advanced once and one empty item. -/
theorem startNops {tail : List UInt8}
    (prog : Program p m base sp fs err canary ret r data stop (0 :: tail))
    (limit : (0 :: tail).length ≤ 10000)
    (off : (r 2).truncate 32 &&& 64 = 0)
    (reserved : LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (separate : Eval.Outside err (r 9) (r 7) 24)
    (reader : Span live (base + 0xd3b0) coreAMD64GetOp.size)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ t fresh, Via p live response (base + 1094) low fresh ⟨base, r, f, m, fs⟩ t ∧
      StackMove.Allocation live p fresh ∧
      NopSite p live r m base low sp fs err ret data stop fresh 0 t := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, ⟨site, tls, ⟨top, bp, obj⟩, ok, cursor, code,
      item, depth, active, minimal, last, stack, ver, refs⟩, frame, exit, count⟩ :=
    firstTokenCount (f := f) prog limit (.inl rfl)
  dsimp only at site tls top bp obj ok cursor code item depth active minimal last stack ver
  dsimp only at refs frame exit count
  subst pc seg
  obtain ⟨_, ⟨pc, rs', g, mem', seg⟩, branch, dest, thread, same, cur, fp, script⟩ :=
    dispatchWithScript (f := flags) exit top bp ok ver active code item
  dsimp only at dest thread same cur fp script
  subst pc seg mem'
  have prefixRun := run.trans branch
  have below := env.key.2.2.2.1
  have key : readLE mem (fs + 40) 8 = readLE m (fs + 40) 8 := by
    rw [frame _ _ (childGap env.depth below) exit.safe, pending_read m prog.caller.2.2.1]
  have resources := env.after prefixRun key
  have init := stackAfterRead frame env.depth env.output.2.2.2 reserved.away separate empty
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 1094 1190
  have ex := region_span exit.exec fits
  rw [← handler_eq] at mapped ex
  obtain ⟨⟨pc, rs'', flags', out, seg⟩, fresh, via, site, tls, top', bp', saved, kept, alloc,
      vector, header, keep⟩ :=
    insertWithScript (response := response) (f := g) mapped ex resources reserved cur fp
      exit.access (minimal.trans off) stack refs.2.2 init item
      (fun s path => runtime s (prefixRun.trans path))
  dsimp only at site tls top' bp' saved kept vector header keep
  subst pc seg
  have later := transfer exit reserved env.depth
    ⟨env.key.1, below, exit.safe.storeField 352 24 (by decide)⟩ env.key.2.2.2.2
    (via.mapped exit.image exit.exec reserved.image) keep
  have slot := keep.slot reserved env.depth
  have on := congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide) (by decide))
  obtain ⟨_, t, path, dest, thread, current, memory⟩ :=
    copiedToLoop (f := flags') later top' bp' saved env.output.2.1 header (on.trans active)
  rw [kept, script, obj] at current
  refine ⟨t, fresh, (via.prepend prefixRun).append path, alloc, dest, thread, current, ?_⟩
  rw [memory]
  refine ⟨⟨later, (via.prepend prefixRun).mapped prog.reader.code prog.reader.exec reader, ?_,
    ?_, on.trans active, (slot _ _ (by decide) (by decide)).trans last,
    (slot _ _ (by decide) (by decide)).trans stack, ?_, ?_, header, vector, ?_⟩,
    (slot _ _ (by decide) (by decide)).trans cursor, ?_⟩
  · simp (disch := decide) only [References, slot]
    exact refs
  · rw [slot _ _ (by decide) (by decide), depth]
  · rw [slot _ _ (by decide) (by decide), ver]
  · apply item.after
    intro i hi
    dsimp only
    simp only [BitVec.add_assoc]
    rw [slot _ _ _ _]
    all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro a n region safe
    exact (keep _ _ ⟨region.1, region.2.1, safe.storeField 352 24 (by decide)⟩ region.2.2).trans
      (frame _ _ (childGap env.depth region.2.1) safe)
  rw [slot _ _ (by decide) (by decide), count]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Copy
