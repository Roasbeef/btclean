import BtcLean.Impl.ISA.X86.EvalDupEmptyInvoke
import BtcLean.Impl.ISA.X86.EvalDupPlaced
import BtcLean.Impl.ISA.X86.EvalEmptySlots

/-!
  # Duplicating an empty top vector on x86-64

  The helper doubles the full array and appends a null header. The null
  temporary then bypasses the delete and reaches the depth check.

  Checked claims:
  * The handler needs one array request and one release at the old size.
  * All earlier headers are relocated and the new top is null.
  * The loop resumes with the caller frame intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove GrowthInputs)
open StackItems (Items withItems Contents Backed)
open VectorFrame (zeroAdd addZero)
open Payload (above NullCalls NullService withBuffer sparePrepared sparePrepared_frame)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m out : Memory} {f : Flags} {r : Nat → Word}
  {bias sp low fs canary stack old array script a : Word} {count n : Nat} {s t u : State}
  {response : State → Option State} {items : Items}

/-- The helper sees two equal source cursors and the full array. -/
theorem EmptySource.growth (env : EmptySource p live m bias sp low fs canary stack old count)
    (path : CheckedTrace p s t) (same : s.mem = m)
    (call : AtGrowth bias sp fs stack script (lastSlot old count) t) (kept : EmptyKept sp m t.mem)
    (temp : Output.Header t.mem (sp + 736#64) 0 0 0) :
    GrowthInputs p live t.mem t.regs bias low fs canary old count ∧
      readLE t.mem (t.regs 2 + 8) 8 = readLE t.mem (t.regs 2) 8 := by
  obtain ⟨_, _, top, _, _, dst, last, src, link⟩ := call
  have h := env.caller
  have key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8 := by
    rw [same]
    exact kept _ _ (linkGap h.depth (h.key.2.2.2.1.storeField 16 120 (by decide)))
      (env.frame.2.2.2.2.storeField 736 24 (by decide))
  have head := env.head.after (out := t.mem) fun i hi =>
    kept _ _ ((linkGap h.depth (h.output.2.2.2.storeField 16 120 (by decide))).field i 8 hi)
      ((env.frame.2.2.2.1.field 736 24 (by decide)).flip.field i 8 hi)
  rw [slotEnd old env.depth.1] at head last
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨by rw [dst]; exact head, last⟩, env.storage, env.depth⟩, ?_⟩
  · rw [top, dst, BitVec.sub_add_cancel]
    exact Eval.Copy.Resources.after (same ▸ h) path key
  · rw [top, link, site, BitVec.add_assoc]
    exact (env.exec.2 6875 (by decide +kernel)).1
  · exact ⟨env.release.1, preserve path (same ▸ env.release.2.1) env.release.2.2,
      env.release.2.2⟩
  · rw [src, dst]
    exact ⟨env.frame.2.2.1.field 736 24 (by decide), Spend.xSlot env.frame.1 (by decide),
      ((above h.depth).storeField 16 112 (by decide)).field 736 24 (by decide),
      env.frame.2.2.2.1.field 736 24 (by decide)⟩
  rw [src]
  exact temp.2.1.trans temp.1.symm

/-- The checked handler with its one growth call and no payload calls. -/
def EmptyInserted (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp low fs stack old array : Word) (count : Nat) (s u : State) : Prop :=
  ∃ call back, CheckedTrace p s call ∧
    AtGrowth bias sp fs stack (s.regs 12) (lastSlot old count) call ∧
    NullCalls p live response bias low old array count call back ∧ CheckedTrace p back u

/-- The helper return keeps the interpreter state, relocates every
header and leaves the temporary null. -/
theorem emptyRelocated (env : EmptySource p live m bias sp low fs canary stack old count)
    (call : AtGrowth bias sp fs stack script (lastSlot old count) t) (kept : EmptyKept sp m t.mem)
    (temp : Output.Header t.mem (sp + 736#64) 0 0 0)
    (post : StackCopy.Appended live t.regs (low + 16) fs old array 0 count t.mem [] u) :
    u.pc = site bias + 219 ∧ u.fsBase = fs ∧ Live sp script u.regs ∧
      Effects live low sp stack m u.mem ∧ Placed stack old array 0 count [] m u.mem ∧
      Output.Header u.mem (sp + 736#64) 0 0 0 := by
  obtain ⟨_, _, top, fp, obj, dst, _, _, link⟩ := call
  obtain ⟨addr, tls, restored, head, item, prior, keep⟩ := post
  rw [top, link] at addr
  rw [dst] at head keep
  have depth := env.caller.depth
  have stayed : Effects live low sp stack m u.mem := by
    intro a k span scratch frame slot
    exact (keep _ _ span (Output.narrow scratch (by decide)) slot).trans
      (kept _ _ (linkGap depth scratch) frame)
  have rsp := restored.1
  rw [top, BitVec.sub_add_cancel] at rsp
  have below := linkGap depth (env.storage.apart env.caller.frame).flip
  have apart := (env.storage.apart env.frame.2.2.1).flip.storeField 736 24 (by decide)
  refine ⟨addr, tls, ⟨rsp, restored.2.2.1.trans fp, restored.2.2.2.1.trans obj⟩, stayed,
    ⟨head, ?_, item⟩, temp.after ?_⟩
  · intro i hi a b c header
    have fits : 24 * i + 24 ≤ 24 * count := by omega
    exact prior i hi a b c (header.after fun j hj => kept _ _
      ((below.field (24 * i) 24 fits).field j 8 hj)
      ((apart.field (24 * i) 24 fits).field j 8 hj))
  intro i hi
  exact keep _ _ ((env.frame.2.2.1.field 736 24 (by decide)).field i 8 hi)
    ((((above depth).storeField 16 112 (by decide)).field 736 24 (by decide)).field i 8 hi)
    ((env.frame.2.2.2.1.field 736 24 (by decide)).field i 8 hi)

/-- From a full stack whose next depth is legal, the handler returns
to the loop with one more null slot. -/
theorem handlerEmpty (env : EmptySource p live m bias sp low fs canary stack old count)
    (room : count < 1000) (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0)
    (runtime : NullService p live response bias low old count ⟨site bias, r, f, m, fs⟩) :
    ∃ array t,
      EmptyInserted p live response bias sp low fs stack old array count
        ⟨site bias, r, f, m, fs⟩ t ∧
      DataAllocation (beforeMove live old count) p array (48 * count) ∧
      Placed stack old array 0 count [] m t.mem ∧ Effects live low sp stack m t.mem ∧
      t.pc = bias + coreAMD64EvalScriptBase + 723 ∧ t.fsBase = fs ∧ Live sp (r 12) t.regs := by
  obtain ⟨call, path, at', kept, temp⟩ := emptyInvoke (f := f) env top bp
  obtain ⟨inputs, equal⟩ := env.growth path rfl at' kept temp
  obtain ⟨header, release⟩ := runtime call path
  obtain ⟨pc, rs, flags, heap, seg⟩ := call
  obtain ⟨dest, tls, _⟩ := id at'
  dsimp only at dest tls inputs equal
  subst pc seg
  obtain ⟨array, moved, back, move, slots, deleted, before, u, trace, ret, step, post⟩ :=
    StackCopy.returns_nullGrowth (f := flags) inputs equal header release
  obtain ⟨site', thread, regs, effects, placed, null⟩ := emptyRelocated env at' kept temp post
  have run := path
  obtain ⟨pc, rt, fl, out, seg⟩ := u
  dsimp only at site' thread regs effects placed null
  subst pc seg
  have fits : 6656 + 258 ≤ coreAMD64EvalScript.size := by decide +kernel
  have ex : UserSpan p.executable (site bias) handler.size := by
    rw [handler_eq]
    exact region_span env.exec fits
  have image := region_mapped (env.imageAfter effects env.image env.exec env.text) 6656 258
  rw [← handler_eq] at image
  have offset : site bias + -6018 = bias + coreAMD64EvalScriptBase + 638 := by
    rw [site, BitVec.add_assoc]
    rfl
  obtain ⟨_, ⟨pc, rv, fv, mv, seg⟩, skip, loc, thread, rsp, fp, obj, same⟩ :=
    emptyRelease (f := fl) (fs := fs) image regs.2.1 env.frame.1 null.1
      (show (site bias + -6018).toNat < 2 ^ 47 by
        rw [offset]; exact (env.exec.2 638 (by decide +kernel)).1) ex
  dsimp only at loc thread rsp fp obj same
  subst mv seg
  replace loc : pc = site bias + -6018 := loc
  rw [offset] at loc
  subst pc
  have wide : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped (env.imageAfter effects env.image env.exec env.text) 0 2048
  have bodyEx := region_span env.exec wide
  rw [BitVec.add_zero, ← body_eq] at code bodyEx
  have slot := env.slot effects
  obtain ⟨_, t, test, next, memory, fsEq, keep⟩ :=
    limit (n := count + 1) (k := 0) (fs := fs) (f := fv) (r := rv) code (fp.trans regs.2.1)
      env.frame.1 env.caller.output.2.1 ((slot _ _ (by decide) (by decide)).trans env.arg)
      placed.1.1 placed.1.2.1 ((slot _ _ (by decide) (by decide)).trans alt)
      ((slot _ _ (by decide) (by decide)).trans last) (by omega) (by decide)
      (env.exec.2 8016 (by decide +kernel)).1 bodyEx
  rw [ite_eq_right (by omega)] at next
  refine ⟨array, t, ⟨_, _, path, at', ⟨moved, back, before, move, deleted, trace, ret, step⟩,
    skip.trans test⟩, slots, memory.symm ▸ placed, memory.symm ▸ effects, next, fsEq,
    ⟨(keep 4 (by decide)).trans (rsp.trans regs.1),
      (keep 5 (by decide)).trans (fp.trans regs.2.1),
      (keep 12 (by decide)).trans (obj.trans regs.2.2)⟩⟩

/-- The relocated headers and the null copy represent the original
items with an additional empty top. -/
theorem Placed.appendEmpty (h : Placed stack old array 0 items.length [] m out)
    (contents : Contents m old items)
    (owned : Backed live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (temp : Span live (sp + 736#64) 24)
    (obj : Span live stack 24)
    (slots : DataAllocation (beforeMove (withItems live items) old items.length)
      p array (48 * items.length))
    (kept : Effects (withItems live items) low sp stack m out) :
    Payload.Initial.Entries p live out array (2 * items.length) (items ++ [(0, [])]) := by
  have prior := owned.protectedReads (m := m) (out := out) fun a k span gap =>
    kept a k span (gap _ _ frame) (gap _ _ temp) (gap _ _ obj)
  have space : DataAllocation (withItems live items) p array (48 * items.length) :=
    StackItems.restrictFresh slots fun _ h => .inl h
  have same : StackItems.buffers (items ++ [(0, [])]) = StackItems.buffers items := by
    simp [StackItems.buffers]
  refine ⟨contents.append h.2.1 prior h.2.2, ⟨?_, same.symm ▸ owned.owned⟩, ?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with early | added
    · exact owned.null a early
    simpa using added
  rw [← Nat.mul_assoc, ← StackItems.withItems_buffers, same, StackItems.withItems_buffers]
  exact space

end BtcLean.Impl.ISA.X86.Eval.Dup
