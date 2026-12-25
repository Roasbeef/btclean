import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalHelperCall
import BtcLean.Impl.ISA.RV64.CoreEvalMultiClean
import BtcLean.Impl.ISA.RV64.CoreEvalMultiEndCode

/-!
  # The end of OP_CHECKMULTISIG on RV64

  After the operands only one element is left, which the rule about dummy
  elements may want to be empty. It is replaced by the answer. The verifying
  form removes the answer again. Then the copy of the script code is
  released, also after an error.

  Checked claims:
  * A dummy element that is not empty fails with the status for it.
  * A false answer to the verifying form fails with its own status.
  * In all other cases the next opcode sees the stack of the reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (encodeBool)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell data old out back a : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n i j c cap room outCap : Nat} {code last : List UInt8}
  {rows : List StackRow} {row : StackRow} {g r : Nat → Word} {u : State} {post : State → Prop}
  {flags : Script.Flags} {verify ok : Bool}

/-- A temporary block is released by the free function. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreEval.Stage.free
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows ((a, j) :: temp))
    (call : Calling E.sp g m (HeapService.free).base back u) (even : back.toNat % 2 = 0)
    (block : u.regs 10 = a)
    (next : ∀ v, CallSite E.sp g back v → H.Keeps [(a, j), callRange E.sp] u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out outCap rows temp →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have order : (stageBlocks old room out outCap rows ((a, j) :: temp) ++ mine).Perm
      ((a, j) :: (stageBlocks old room out outCap rows temp ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out outCap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this
  have work := h.work.perm order
  have named : (a, j) ∈ stageBlocks old room out outCap rows ((a, j) :: temp) := by
    simp [stageBlocks]
  refine giveBack fixed.ses fixed.frame (by decide) call even work trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩ block
    fun v site effect work' trail => next v site effect.keeps ?_
  have away := h.away (fixed.frame.slot 18446744073709547520#64 4096 (by decide))
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  refine h.after fixed effect.keeps (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside),
      spots_apart (os := [(18446744073709547520#64, 4096)]) (by decide)⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide)))⟩)
    (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [stageBlocks, mem]),
      List.forall_mem_singleton.mpr away.1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _ (mem_stageBlocks mem)),
      List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem)⟩)
    work' ⟨news, trail, fun b mem => own b ?_⟩
  simp only [stageBlocks, List.mem_append, List.mem_cons] at mem ⊢
  tauto

/-- What the release needs to know about the copy of the script code. -/
structure Copied (m : Memory) (E : EvalCall) (data : Word) (cap c : Nat) : Prop where
  /-- The size field. -/
  field : readLE m (E.sp + 924#64) 4 = word (sizeField cap c)
  /-- A script in the object is short. -/
  inline : cap = 0 → c ≤ 28
  /-- The size is small. -/
  small : c < 2 ^ 30
  /-- The pointer to a block. -/
  ptr : cap ≠ 0 → readLE m (E.sp + 896#64) 8 = data

/-- The script object has these fields. -/
theorem Copied.of (h : HeapScript m (E.sp + 896#64) data cap code) (small : code.length < 2 ^ 30) :
    Copied m E data cap code.length := by
  have field := h.field
  rw [BitVec.add_assoc] at field
  refine ⟨field, fun none => ?_, small, fun some => ?_⟩
  · rcases h.form with ⟨le, -⟩ | ⟨some, -⟩
    · exact le
    · omega
  · rcases h.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr

/-- Steps that keep the frame keep them. -/
theorem Copied.same (h : Copied m E data cap c) (same : Upper E m heap) :
    Copied heap E data cap c :=
  ⟨(same _ _ (by decide)).trans h.field, h.inline, h.small,
    fun some => (same _ _ (by decide)).trans (h.ptr some)⟩

/-- A new status keeps the frame. -/
theorem upper_status (fixed : EvalFixed p H lib S base start cell E)
    (keep : Changes [(E.err, 4)] m heap) : Upper E m heap := fun o i above =>
  keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr
    (fixed.errApart.mono (E.slot o i above.1)).symm))

/-- The local variables in registers after the cleanup. -/
theorem endHold (h : Regs (endLive E ok) r) : EvalHold E r := by
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all h
  simp only [EvalHold, EvalCall.live, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩

/-- The two other registers at the end. -/
def endExtra (ok : Bool) : List (Nat × Word) := [(8, if ok then 1 else 0), (20, third)]

theorem endExtra_of (h : Regs (endLive E ok) r) : Regs (endExtra ok) r := by
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all h
  exact List.forall_mem_cons.mpr ⟨r8, List.forall_mem_singleton.mpr r20⟩

theorem endExtra_saved : ∀ v ∈ endExtra ok, v.1 ∈ saved :=
  List.forall_mem_cons.mpr ⟨by simp [saved], List.forall_mem_singleton.mpr (by simp [saved])⟩

/-- Together these are all registers. -/
theorem endOf (hold : EvalHold E r) (extra : Regs (endExtra ok) r) : Regs (endLive E ok) r := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have r8 : r 8 = if ok then 1 else 0 := extra (8, _) List.mem_cons_self
  have r20 : r 20 = third := extra (20, _) (.tail _ (.head _))
  simp [Regs, endLive, *]

/-- A successful end releases the copy and goes on with the next opcode. -/
theorem releasePhase (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c) (pc : u.pc = evalEntry + 12144)
    (live : Regs (endLive E ok) u.regs)
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, mem, live, state⟩ := release (fixed.linked.work fixed.ses h.work) room' live
    copied.field copied.inline copied.small copied.ptr
  have r20 := (endLive_all live).2.2.2.2.2.2.2.1
  refine .code path ?_
  rw [← mem] at h
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    rw [scriptBlocks_none] at h
    exact next.counted fixed h ⟨state, endHold live⟩ r20
  rw [ite_eq_right none] at state
  obtain ⟨pc, link, block⟩ := state
  rw [blocks_some none] at h
  refine h.free fixed ⟨pc, rfl, link, (endHold live).all.1, fun _ _ => rfl⟩ (by decide) block
    fun v site keep stage => ?_
  have hold := (endHold live).back site
  have live2 := endOf (ok := ok) hold (fun v mem =>
    (site.kept v.1 (endExtra_saved v mem)).trans (endExtra_of live v mem))
  have pc := site.pc
  obtain ⟨pc0, r2, m2⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc, mem, live3⟩ := released (fixed.linked.work fixed.ses stage.work) live2
  exact .code path2 (next.counted fixed (mem ▸ stage) ⟨pc, endHold live3⟩
    (endLive_all live3).2.2.2.2.2.2.2.1)

/-- An error releases it as well. -/
theorem failPhase (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c) (pc : u.pc = evalEntry + 11146)
    (hold : EvalHold E u.regs) (status : readLE u.mem E.err 4 = word i)
    (next : Failing p H lib post S base start E mine k i) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have leave (v : State) {o : Word} (at_ : o = 11156 ∨ o = 12512) (pc : v.pc = evalEntry + o)
      (hold : EvalHold E v.regs) (status : readLE v.mem E.err 4 = word i)
      (h : Stage H S base start E mine k v.mem n old room last out outCap rows []) :
      Served p lib post v := by
    have altAt := h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, pcT, regs, r25, r26, r8, mem⟩ := failed (g := r)
      (fixed.linked.work fixed.ses h.work) room' (fun _ _ => rfl) hold.all.1 altAt altEnd at_
    exact .code path (next t r n old room last out outCap rows hold ⟨pcT, regs, r25, r26, r8, rfl⟩
      (mem ▸ status) (mem ▸ h))
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, state⟩ := failedFree (fixed.linked.work fixed.ses h.work) room' hold.all.1
    copied.field copied.inline copied.small copied.ptr
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, mem, regs⟩ := state
    rw [scriptBlocks_none, ← mem] at h
    exact leave t (.inl rfl) pc (hold.keep fun j own => regs j
      ((by decide : ∀ j ∈ evalKept, j ∈ 2 :: saved) j own)) (mem ▸ status) h
  rw [ite_eq_right none] at state
  obtain ⟨call, block⟩ := state
  have mem := call.mem
  rw [blocks_some none, ← mem] at h
  rw [← mem] at status
  refine h.free fixed call (by decide) block fun v site keep stage => ?_
  have status2 : readLE v.mem E.err 4 = word i := (keep.read (h.work.owned (r := (E.err, 4))
    ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
      (List.forall_mem_cons.mpr ⟨(h.tempAway (r := (data, cap)) (by simp)).mono_right
        fixed.errInside, List.forall_mem_singleton.mpr
          (fixed.errApart.mono (E.slot 18446744073709547520#64 4096 (by decide)))⟩))).trans status
  exact leave v (.inr rfl) site.pc (hold.back site) status2 stage

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
