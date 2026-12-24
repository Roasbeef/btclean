import BtcLean.Impl.ISA.X86.ScriptHashReturn
import BtcLean.Impl.ISA.X86.ScriptHashSnapshot

/-!
  # The common exit of VerifyScript on x86-64

  Checked claims:
  * From the common exit the function releases all of its storage and returns.
  * The caller gets the verdict and the status that were set before.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

/-- The state of the caller after VerifyScript. -/
structure VerifyDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (value code : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (R.sp + 768#64) fs R.g R.back v
  /-- The return value. -/
  value : v.regs 0 = value
  /-- The status word. -/
  status : readLE v.mem R.err 4 = code
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H R.ranges start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs code value out out' : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The epilogue in terms of the caller's state. -/
private theorem leave (fixed : VerifyFixed p H lib S base start fs R)
    (h : ReleaseState H S base start R mine k u.mem vals (0, 0) 0 [] (0, 0) [] code)
    (exits : ∀ v ∈ R.exits, v ∈ vals) (site : CloseSite fs R value out out' (verifyEntry + 836) u)
    (low : (value.truncate 32).zeroExtend 64 = value)
    (next : ∀ v, VerifyDone p H S base start fs R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have canary := (fixed.ses.canary h.state.work).trans fixed.guard
  have at_ (o : Word) (w : Word) (mem : (o, 8, w) ∈ R.exits) : readLE u.mem (R.sp + o) 8 = w :=
    h.state.cells _ (exits _ mem)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, topT, keptT, tlsT, memT, valueT⟩ := verifyFrame (g := R.g) (f := f)
    linked (fixed.frame.room fixed.ses (by decide)) frame fixed.ses.tls canary
    (at_ 696#64 _ (by simp [VerifyCall.exits])) (at_ 712#64 _ (by simp [VerifyCall.exits]))
    (at_ 720#64 _ (by simp [VerifyCall.exits])) (at_ 728#64 _ (by simp [VerifyCall.exits]))
    (at_ 736#64 _ (by simp [VerifyCall.exits])) (at_ 744#64 _ (by simp [VerifyCall.exits]))
    (at_ 752#64 _ (by simp [VerifyCall.exits])) (at_ 760#64 _ (by simp [VerifyCall.exits]))
    fixed.user
  obtain ⟨news, trail, -⟩ := h.state.trail
  exact .code path (next t ⟨⟨pcT, topT, keptT, tlsT, path.direction.trans df⟩,
    by rw [valueT, r12, low], memT.symm ▸ h.status, memT.symm ▸ h.state.work,
    news, memT.symm ▸ trail⟩)

/-- The variables at the common exit. -/
def closeCells (R : VerifyCall) (out : Word) (cap : Nat) (out' : Word) (n' cap' : Nat) :
    List (Word × Nat × Word) :=
  R.exits ++ [(56#64, 8, out' + word (24 * n')), (80#64, 8, word (24 * cap')),
    (128#64, 8, out + word (24 * cap))]

/-- They lie above the scratch space and apart from the slot of the loops. -/
private theorem closeAbove {n' : Nat} : Above (closeCells R out cap out' n' cap') ∧
    ∀ z ∈ cellSlots (closeCells R out cap out' n' cap'), SlotsApart (88#64, 8) z := by
  constructor <;>
  · intro z mem
    simp only [closeCells, VerifyCall.exits, cellSlots, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> decide

/-- The two orders of the blocks. -/
private theorem order : (verifyBlocks out cap rows out' cap' rows' []).Perm
    (releaseBlocks (out', 24 * cap') rows' (out, 24 * cap) rows) := by
  simp only [verifyBlocks, releaseBlocks, stackBlocks, List.append_nil]
  refine List.perm_append_comm.trans ?_
  exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])

/-- From the common exit with both stacks back to the caller. -/
theorem verifyExit (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem
      (R.exits ++ [(56#64, 8, out' + word (24 * rows'.length)), (80#64, 8, word (24 * cap'))])
      out cap rows out' cap' rows' [])
    (site : CloseSite fs R value out (out + word (24 * rows.length)) (verifyEntry + 645) u)
    (r14 : u.regs 14 = out') (status : readLE u.mem R.err 4 = code)
    (low : (value.truncate 32).zeroExtend 64 = value)
    (next : ∀ v, VerifyDone p H S base start fs R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have big := h.stack.stop
  have small := h.stack.small
  have small' := h.copy.small
  have fits := h.stack.fits
  have fits' := h.copy.fits
  rw [BitVec.add_assoc] at big
  obtain ⟨above, gap⟩ := closeAbove (R := R) (out := out) (cap := cap) (out' := out')
    (n' := rows'.length) (cap' := cap')
  have state : ReleaseState H S base start R mine k u.mem
      (closeCells R out cap out' rows'.length cap') (out', 24 * cap') out' rows'
      (out, 24 * cap) rows code := by
    refine ⟨⟨?_, (h.state.perm ?_).work, (h.state.perm ?_).trail⟩, h.copy.rows,
      .head (by omega), by dsimp only; omega, h.stack.rows, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, ?_, ?_, status⟩
    · intro v mem
      simp only [closeCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with mem | rfl | rfl | rfl
      · exact h.cells v (List.mem_append_left _ mem)
      · exact h.cells _ (by simp)
      · exact h.cells _ (by simp)
      · exact big
    · exact order
    · exact order
    · exact (by simp : 24 * cap' = 0 ↔ cap' = 0).trans h.copy.null
    · exact (by simp : 24 * cap = 0 ↔ cap = 0).trans h.stack.null
  refine closeCopy fixed state above gap (by simp [closeCells]) (by simp [closeCells]) site r14
    fun v site h => ?_
  exact closeStack fixed h above gap rfl (by simp [closeCells]) site fun v site h =>
    leave fixed h (fun v mem => List.mem_append_left _ mem) site low next

/-- The exit after a failed unlocking script, where there is no copy. -/
theorem verifyExitFirst (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem R.exits out cap rows 0 0 [] [])
    (site : VerifySite fs R (verifyEntry + 736) u) (r12 : u.regs 12 = value)
    (status : readLE u.mem R.err 4 = code) (low : (value.truncate 32).zeroExtend 64 = value)
    (next : ∀ v, VerifyDone p H S base start fs R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have big := h.stack.stop
  have last := h.stack.last
  have small := h.stack.small
  have fits := h.stack.fits
  rw [BitVec.add_assoc] at big last
  obtain ⟨above, gap⟩ := closeAbove (R := R) (out := out) (cap := cap) (out' := 0)
    (n' := 0) (cap' := 0)
  have sub (z : Word × Nat × Word) (mem : z ∈ R.exits ++ [(128#64, 8, out + word (24 * cap))]) :
      z ∈ closeCells R out cap 0 0 0 := by
    simp only [closeCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  have subSlots (z : Word × Nat)
      (mem : z ∈ cellSlots (R.exits ++ [(128#64, 8, out + word (24 * cap))])) :
      z ∈ cellSlots (closeCells R out cap 0 0 0) := by
    obtain ⟨v, own, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨v, sub v own, rfl⟩
  have state : ReleaseState H S base start R mine k u.mem
      (R.exits ++ [(128#64, 8, out + word (24 * cap))]) (out, 24 * cap) out rows
      (0, 0) [] code := by
    refine ⟨⟨?_, (h.state.perm ?_).work, (h.state.perm ?_).trail⟩, h.stack.rows,
      .head (by omega), by dsimp only; omega, fun i lt => absurd lt (Nat.not_lt_zero _), le_rfl,
      by dsimp only; omega, by decide, ?_, by simp, status⟩
    · intro v mem
      rcases List.mem_append.mp mem with mem | mem
      · exact h.cells v mem
      · obtain rfl := List.mem_singleton.mp mem
        exact big
    · exact order.trans (by simp [releaseBlocks, rowBlocks, scriptBlocks, List.perm_append_comm])
    · exact order.trans (by simp [releaseBlocks, rowBlocks, scriptBlocks, List.perm_append_comm])
    · exact (by simp : 24 * cap = 0 ↔ cap = 0).trans h.stack.null
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, -⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, t3, t13, regs, same⟩ := freeLoad (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) frame
    h.stack.first last
  refine .code path (closeStack fixed (same.symm ▸ state) (fun z mem => above z (subSlots z mem))
    (fun z mem => gap z (subSlots z mem)) rfl (by simp) ⟨pcT, tlsT, path.direction.trans df,
      (regs 4 (by decide) (by decide)).trans top, (regs 5 (by decide) (by decide)).trans frame,
      (regs 12 (by decide) (by decide)).trans r12, t13, t3⟩ fun v site h => ?_)
  exact leave fixed h (fun v mem => List.mem_append_left _ mem) site low next

end BtcLean.Impl.ISA.X86.ScriptHash
