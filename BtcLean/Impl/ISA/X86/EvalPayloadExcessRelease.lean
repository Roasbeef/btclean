import BtcLean.Impl.ISA.X86.EvalPayloadExcessFlag

/-!
  # The x86-64 reader release after stack overflow

  The combined depth check fails while the reader is still
  allocated. The caller passes its capacity to the same sized
  delete used on success and preserves a false result in R14.

  Checked claims:
  * The reached linked delete uses the reader pointer and allocation size.
  * Its actual ABI response returns to the canary check with a false result.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

namespace Excess

/-- Any false return with a null alternate stack and a nonempty
reader allocation reaches sized delete with its original capacity
and the interpreter link at +1438. -/
theorem call (mapped : Mapped base body m) (access : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (cur : r 13 = 0) (endAlt : r 15 = 0)
    (no : r 14 = 0) (vec : readLE m (sp + 288#64) 8 = buf)
    (limit : readLE m (sp + 304#64) 8 = buf + word n) (nonnull : buf ≠ 0)
    (target : (base + 0x2d4540).toNat < 2 ^ 47) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 1344, r, f, m, fs⟩ (fun t =>
      t.pc = deletePC (base + 0xd3b0) ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 14 = 0 ∧ t.regs 7 = buf ∧ t.regs 6 = word n ∧
      t.mem = storeLE 8 m (sp - 8) (base + 1438)) := by
  x86_block mapped
  rw [cur, endAlt, ite_eq_left (by decide)]
  x86_block mapped
  rw [endAlt, ite_eq_left (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [vec, ite_eq_right (by simpa using nonnull)]
  x86_block mapped
  simp only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), write, target, _, .refl, deleteAddress base, rfl,
    rfl, bp, no, rfl, ?_, rfl⟩
  dsimp only
  rw [limit, BitVec.add_comm buf, BitVec.add_sub_cancel]
  rfl

/-- From the reached stack-size error the linked code reports the
failure, calls sized delete on the reader at capacity and resumes
with the false result and protected memory intact. -/
theorem release {protect : Word → Prop}
    (env : Inputs p live m r base sp low fs err canary data k)
    (exit : ExitFrame p heap base sp fs ret err r)
    (mapped : Mapped base coreAMD64EvalScript t.mem)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete t.mem)
    (site : t.pc = base + 8016) (tls : t.fsBase = fs)
    (regs : Live sp (r 6) t.regs) (cur : t.regs 13 = 0) (endAlt : t.regs 15 = 0)
    (slot : readLE t.mem (sp + 152#64) 8 = err)
    (vector : Output.Header t.mem (sp + 288#64) buf last (buf + word cap))
    (nz : buf ≠ 0) (runtime : Releases p protect response base sp buf cap t) :
    ∃ back, ViaDelete p protect response base sp buf cap t back ∧
      back.pc = base + 1438 ∧ back.fsBase = fs ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 0 ∧
      Heap.Preserved protect (sp - 8) 8 (report t.mem err) back.mem := by
  obtain ⟨loc, rs, flags, out, seg⟩ := t
  dsimp only at site tls regs cur endAlt slot vector mapped del
  subst loc seg
  obtain ⟨_, ⟨pc, next, g, mem, thread⟩, path, dest, key, top, bp, first, lastAlt, no, same⟩ :=
    mark (f := flags) (fs := fs) mapped exit.exec exit.access regs.1 regs.2.1 cur
      endAlt slot exit.out
  dsimp only at dest key top bp first lastAlt no same
  subst pc thread mem
  have ptr := (report_read (m := out) (fun nz => (exit.out nz).2.field 288 8
    (by decide))).trans vector.1
  have endAt := vector.2.2
  rw [BitVec.add_assoc] at endAt
  have limit := (report_read (m := out) (fun nz => (exit.out nz).2.field 304 8
    (by decide))).trans endAt
  have code := region_mapped (preserve path mapped exit.exec) 0 2048
  have fetch := region_span exit.exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have read : UserSpan p.readable (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.read.field 112 8 (by decide)
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.write.field 112 8 (by decide)
  have align : (sp - 8).toNat % 16 = 8 := by
    have aligned := env.copy.aligned
    rw [linkAt env.copy.depth, BitVec.toNat_add]
    change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
    omega
  have target : (base + 0x2d4540).toNat < 2 ^ 47 := by
    rw [deleteAddress, ← BitVec.add_zero (deletePC _)]
    exact (env.release.2.2.2 0 (by decide +kernel)).1
  obtain ⟨_, request, run, addr, seg, rsp, saved, answer, arg, size, store⟩ :=
    call (f := g) (fs := fs) code exit.access write top bp first lastAlt no ptr limit
      nz target fetch
  have link : readLE request.mem (sp - 8) 8 = base + 1438 := by rw [store, Scan.read_eight]
  have steps := path.trans run
  have ask : Request p base sp buf cap ⟨base + 8016, rs, flags, out, fs⟩ request :=
    ⟨steps, addr, by rw [addr]; exact preserve steps del env.release.2.2,
      by rw [addr]; exact env.release.2.2, rsp, align, read, link,
      (fetch.2 1438 (by decide +kernel)).1, arg, nz, size⟩
  obtain ⟨back, reply, resume⟩ := runtime request ask
  refine ⟨back, ⟨request, ask, reply, resume⟩, ?_, resume.2.2.1.trans seg,
    (resume.2.2.2.1 5 (by decide)).trans saved,
    (resume.2.2.2.1 14 (by decide)).trans answer, ?_⟩
  · rw [resume.1, rsp, link]
  intro a j span gap
  rw [resume.2.2.2.2.read span, store, gap.read_store]

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
