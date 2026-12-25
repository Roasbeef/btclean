import BtcLean.Impl.ISA.RV64.CoreEvalMultiCleanCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiMiddle
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalStorage
import BtcLean.Impl.ISA.ScriptStays

/-!
  # The removal of the CHECKMULTISIG operands on RV64

  Checked claims:
  * `cleanPhase`: the loop removes the two counts, the keys and the
    signatures and releases their blocks. The copied script code, the opcode
    and the answer stay.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell data old out opc : Word} {E : EvalCall}
  {mine rs temp temp' : List (Word × Nat)} {k n i cap room outCap keys total : Nat}
  {code last : List UInt8} {rows rows' : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop} {flags : Script.Flags} {ok : Bool}

/-- The memory while the operands are removed. -/
structure Loose {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (outCap : Nat) (rows : List StackRow)
    (temp : List (Word × Nat)) (data : Word) (cap : Nat) (code : List UInt8) (opc : Word) :
    Prop where
  /-- The state of the interpreter. -/
  stage : Stage H S base start E mine k m n old room last out outCap rows
    (temp ++ scriptBlocks data cap)
  /-- The copied script code. -/
  script : HeapScript m (E.sp + 896#64) data cap code
  /-- The saved registers. -/
  cells : Cells m E.sp (cleanSpills E)
  /-- The opcode. -/
  opcode : readLE m (E.sp + 204#64) 4 = opc

/-- The slots of these facts. -/
def looseSlots : List (Word × Nat) := [(120#64, 8), (128#64, 8), (204#64, 4), (896#64, 32)]

theorem looseSlots_fit : ∀ z ∈ looseSlots, (z.1 + 65776#64).toNat + z.2 ≤ 67520 := by decide

/-- Steps that miss the slots keep the facts. -/
theorem Loose.step (fixed : EvalFixed p H lib S base start cell E)
    (h : Loose H S base start E mine k m n old room last out outCap rows temp data cap code opc)
    (keep : H.Keeps rs m heap) (gap : ∀ r ∈ rs, ∀ z ∈ spots E.sp looseSlots, Apart r z)
    (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks data cap, Apart r b)
    (stage : Stage H S base start E mine k heap n old room last out outCap rows'
      (temp' ++ scriptBlocks data cap)) :
    Loose H S base start E mine k heap n old room last out outCap rows' temp' data cap code
      opc := by
  have slot (o : Word) (i : Nat) (mem : (o, i) ∈ looseSlots) :
      readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
    have fit := looseSlots_fit (o, i) mem
    have own : (E.sp + o, i) ∈ spots E.sp looseSlots := List.mem_map.mpr ⟨(o, i), mem, rfl⟩
    dsimp only at fit
    exact keep.read (h.stage.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self,
      fixed.frame.slot o i fit⟩) (Clear.apart (r := (E.sp + o, i)) fun r mem' => gap r mem' _ own)
  have cells := h.cells
  simp only [Cells, cleanSpills, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at cells
  refine ⟨stage, ?_, ?_, (slot 204#64 4 (.tail _ (.tail _ (.head _)))).trans h.opcode⟩
  · refine script_keeps h.stage.work h.script (fixed.frame.slot 896#64 32 (by decide))
      (fun b mem => ?_) keep (fun r mem => gap r mem _
        (List.mem_map.mpr ⟨(896#64, 32), by simp [looseSlots], rfl⟩)) gap2
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ mem)))
  · simp only [Cells, cleanSpills, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨(slot 120#64 8 (.head _)).trans cells.1,
      (slot 128#64 8 (.tail _ (.head _))).trans cells.2⟩

/-- The top element leaves the stack. Its block is not released yet. -/
theorem Loose.drop (fixed : EvalFixed p H lib S base start cell E)
    (h : Loose H S base start E mine k m n old room last out outCap (rows ++ [row]) [] data cap
      code opc) :
    Loose H S base start E mine k (storeLE 8 m (E.vec + 8#64) (nextPlace out rows)) n old room last
      out outCap rows row.blocks data cap code opc := by
  have work := h.stage.work
  have inS : ISA.Part (E.vec + 8#64, 8) S := (vecEnd E).trans fixed.inside
  have inside : ∀ r ∈ [(E.vec + 8#64, 8)], ∃ q ∈ S :: (stageBlocks old room out outCap
      (rows ++ [row]) ([] ++ scriptBlocks data cap) ++ mine), ISA.Part r q :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, inS⟩
  have keep : H.Keeps [(E.vec + 8#64, 8)] m (storeLE 8 m (E.vec + 8#64) (nextPlace out rows)) :=
    .changes storeLE_changes fun r mem => work.owned (inside r mem)
  refine h.step fixed keep (List.forall_mem_singleton.mpr fun z mem => ?_)
    (List.forall_mem_singleton.mpr fun b mem => ?_) ?_
  · exact ((fixed.apart.mono (E.slots looseSlots_fit z mem)).mono_right (vecEnd E)).symm
  · exact ((h.stage.tempAway (List.mem_append_right _ mem)).mono_right inS).symm
  · exact h.stage.drop (os := []) fixed (by simpa [dropRanges, spots] using storeLE_changes)
      (by simp) (by simp) (X86.StackReads.eight _ _ _)

/-- The block of the element that left the stack is released. -/
private theorem Loose.destroy {a back : Word} {j : Nat}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loose H S base start E mine k u.mem n old room last out outCap rows [(a, j)] data cap code
      opc)
    (call : Calling E.sp u.regs u.mem (HeapService.delete).base back u) (even : back.toNat % 2 = 0)
    (block : u.regs 10 = a) (count : u.regs 11 = word j) (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp u.regs back v →
      Loose H S base start E mine k v.mem n old room last out outCap rows [] data cap code opc →
      Served p lib post v) : Served p lib post u := by
  refine h.stage.destroy (temp := scriptBlocks data cap) fixed call even block count short
    fun v site keep stage => next v site ?_
  have outer : Apart (a, j) S := h.stage.tempAway List.mem_cons_self
  have apart := (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp h.stage.work.apart).1).2.1).2.1).1
  refine h.step fixed keep (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots looseSlots_fit z mem).trans fixed.frame.inside), List.forall_mem_singleton.mpr
      (List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709547520#64, 4096)])
        (by decide)))⟩)
    (List.forall_mem_cons.mpr ⟨apart, List.forall_mem_singleton.mpr fun b mem =>
      ((h.stage.tempAway (List.mem_append_right _ mem)).mono_right
        (fixed.frame.slot 18446744073709547520#64 4096 (by decide))).symm⟩) stage

/-- The loop registers survive a call. -/
private theorem loopCalled {j : Nat} {g : Nat → Word} {pc : Word} {v : State}
    (h : Regs (loopLive E j keys ok) g) (site : CallSite E.sp g pc v) :
    Regs (loopLive E j keys ok) v.regs :=
  h.called [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 27] rfl (by decide) (loopLive_all h).1
    site

/-- One pass of the loop up to its counter. -/
private theorem cleanOne {j : Nat} {front : List StackRow}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loose H S base start E mine k u.mem n old room last out outCap (front ++ [row]) [] data cap
      code opc)
    (pc : u.pc = evalEntry + 12016) (live : Regs (loopLive E j keys ok) u.regs) (few : keys < 64)
    (first : u.regs 13 = out) (end_ : u.regs 26 = out + word (24 * (front.length + 1)))
    (next : ∀ v, v.pc = evalEntry + 12074 → Regs (loopLive E j (keys - 1) ok) v.regs →
      v.regs 13 = out → v.regs 26 = nextPlace out front →
      Loose H S base start E mine k v.mem n old room last out outCap front [] data cap code opc →
      Served p lib post v) : Served p lib post u := by
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec : Span p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨header, -, most, source, away, -⟩ := h.stage.top fixed
  have up : nextPlace out front + 24#64 = out + word (24 * (front.length + 1)) := by
    rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add (24 * front.length) 24)
  have differ : (nextPlace out front + 24#64 == out) = false := by
    rw [up, beq_eq_false_iff_ne]
    intro eq
    have : word (24 * (front.length + 1)) = 0 := by
      have := congrArg (· - out) eq
      simpa [BitVec.add_comm out] using this
    have := congrArg BitVec.toNat this
    rw [X86.Counts.value (by omega)] at this
    simp at this
  have dropped := h.drop fixed
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, mem, live, state⟩ := cleanStep (fixed.linked.work fixed.ses h.stage.work) live
    first (end_.trans up.symm) few differ writeVec fixed.vecEven source
    (place_even h.stage.even front) ((h.stage.topVec fixed).mono (vecEnd E)).reads header.first
    header.stop
  refine .code path ?_
  rw [← mem] at dropped
  by_cases none : row.ptr = 0
  · rw [ite_eq_left none] at state
    obtain ⟨pc, first, end_⟩ := state
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, header.null.mpr none, scriptBlocks_none]
    rw [empty] at dropped
    exact next t pc live first end_ dropped
  · rw [ite_eq_right none] at state
    obtain ⟨pc, link, dst, count⟩ := state
    rw [StackRow.blocks, blocks_some fun eq => none (header.null.mp eq)] at dropped
    refine dropped.destroy fixed ⟨pc, rfl, link, (loopLive_all live).1, fun _ _ => rfl⟩ (by decide)
      dst count (lt_of_le_of_lt header.small (by decide)) fun v site h => ?_
    have live := loopCalled live site
    have pc := site.pc
    have head := h.stage.stack.first
    have end_ := h.stage.stack.last
    obtain ⟨pc0, r2, m2⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨w, path2, pc, mem, live, first, last⟩ := cleanReload
      (fixed.linked.work fixed.ses h.stage.work) live readVec fixed.vecEven head end_
    exact .code path2 (next w pc live first last (mem ▸ h))

/-- The loop removes the operands. -/
private theorem cleanLoop (fixed : EvalFixed p H lib S base start cell E) :
    ∀ (total : Nat) {rows : List StackRow} {keys : Nat} {u : State},
    Loose H S base start E mine k u.mem n old room last out outCap rows [] data cap code opc →
    u.pc = evalEntry + 12016 → Regs (loopLive E (total + 1) keys ok) u.regs → keys < 64 →
    total + 1 < 64 → total + 1 < rows.length → u.regs 13 = out →
    u.regs 26 = out + word (24 * rows.length) →
    (∀ v keys, v.pc = evalEntry + 12080 → Regs (loopLive E 0 keys ok) v.regs → v.regs 13 = out →
      v.regs 26 = out + word (24 * (rows.length - (total + 1))) →
      Loose H S base start E mine k v.mem n old room last out outCap
        (rows.take (rows.length - (total + 1))) [] data cap code opc → Served p lib post v) →
    Served p lib post u := by
  intro total
  induction total with
  | zero | succ total ih =>
    intro rows keys u h pc live few small some first end_ next
    obtain ⟨front, row, rfl⟩ : ∃ front row, rows = front ++ [row] := by
      rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, eq⟩
      · simp at some
      · exact ⟨front, row, eq⟩
    simp only [List.length_append, List.length_singleton] at some end_ next
    refine cleanOne fixed h pc live few first end_ fun v pc live first end_ h => ?_
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, pc, mem, live, first', end'⟩ := cleanCount
      (fixed.linked.work fixed.ses h.stage.work) live (by omega) small
    refine .code path ?_
    rw [← mem] at h
    first
    | exact next t _ pc live (first'.trans first) ((end'.trans end_).trans (by simp [nextPlace]))
        (by simpa using h)
    | rw [ite_eq_right (by omega)] at pc
      refine ih h pc live (by omega) (by omega) (by omega) (first'.trans first) (end'.trans end_)
        fun v keys pc live first end_ h => next v keys pc live first ?_ ?_
      · rwa [show front.length + 1 - (total + 1 + 1) = front.length - (total + 1) by omega]
      · rw [show front.length + 1 - (total + 1 + 1) = front.length - (total + 1) by omega,
          List.take_append_of_le_length (by omega)]
        exact h

/-- The whole cleanup removes all operands but the last and keeps the answer. -/
theorem cleanPhase (fixed : EvalFixed p H lib S base start cell E)
    (stage : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (script : HeapScript u.mem (E.sp + 896#64) data cap code)
    (flagsArg : E.flags = X86.Eval.Consensus.argument flags)
    (countAt : readLE u.mem (E.sp + 168#64) 8 = word keys) (few : keys < 64)
    (pc : u.pc = evalEntry + 11998)
    (live : Regs (cleanLive E (total + 1) ok out (out + word (24 * rows.length))) u.regs)
    (small : total + 1 < 64) (some : total + 1 < rows.length)
    (next : ∀ v, v.pc = evalEntry + 12092 → Regs (endLive E ok) v.regs → v.regs 13 = out →
      v.regs 26 = out + word (24 * (rows.length - (total + 1))) →
      Stage H S base start E mine k v.mem n old room last out outCap
        (rows.take (rows.length - (total + 1))) (scriptBlocks data cap) →
      HeapScript v.mem (E.sp + 896#64) data cap code →
      readLE v.mem (E.sp + 204#64) 4 = readLE u.mem (E.sp + 204#64) 4 → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have flagsAt := stage.cells (56#64, 8, E.flags) (by simp [EvalCall.cells])
  have fits := le_trans stage.stack.fits stage.stack.small
  have policy : 16384#64 &&& E.flags = 0 := by
    rw [flagsArg, BitVec.and_comm]
    exact (X86.Eval.Consensus.masks flags).2.1
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, live, first, end_, keep, cells⟩ := cleanSetup
    (fixed.linked.work fixed.ses stage.work) room' live countAt flagsAt policy
  have keeps : H.Keeps (spots E.sp [(120#64, 16)]) m0 t.mem :=
    .changes keep (fixed.frame.owned stage.work (by decide))
  have parts := fixed.frame.slots (os := [(120#64, 16)]) (by decide)
  have loose : Loose H S base start E mine k t.mem n old room last out outCap rows [] data cap code
      (readLE m0 (E.sp + 204#64) 4) := by
    refine ⟨stage.changes fixed keep (by decide) (by decide), ?_, cells, ?_⟩
    · refine script_keeps stage.work script (fixed.frame.slot 896#64 32 (by decide))
        (fun b mem => ?_) keeps (List.forall_mem_singleton.mpr (SlotsApart.spots
          (r := (120#64, 16)) (s := (896#64, 32)) (by decide))) fun r mem b own => ?_
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
      · exact ((stage.tempAway own).mono_right (parts r mem)).symm
    · exact keep.read (Clear.apart (r := (E.sp + 204#64, 4)) (List.forall_mem_singleton.mpr
        (SlotsApart.spots (r := (120#64, 16)) (s := (204#64, 4)) (by decide))))
  refine .code path (cleanLoop fixed total loose pc live few small some first end_
    fun v keys pc live first end_ loose => ?_)
  have differ : (out + word (24 * (rows.length - (total + 1))) == out) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have : word (24 * (rows.length - (total + 1))) = 0 := by
      have := congrArg (· - out) eq
      simpa [BitVec.add_comm out] using this
    have := congrArg BitVec.toNat this
    rw [X86.Counts.value (by omega)] at this
    simp at this
    omega
  obtain ⟨pc0, r2, m2⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc, mem, live, first, end_⟩ := cleanLeave
    (fixed.linked.work fixed.ses loose.stage.work) room' live loose.cells first end_ differ
  rw [← mem] at loose
  exact .code path2 (next w pc live first end_ loose.stage loose.script loose.opcode)

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
