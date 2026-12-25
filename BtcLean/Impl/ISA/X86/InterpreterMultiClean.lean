import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.ScriptStays
import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterDrop
import BtcLean.Impl.ISA.X86.InterpreterMultiCleanCode
import BtcLean.Impl.ISA.X86.InterpreterSite
import BtcLean.Impl.ISA.X86.InterpreterStorage

/-!
  # The removal of the CHECKMULTISIG operands on x86-64

  The compiler uses the slot of the stack pointer for another value while
  the operands are removed. The proof follows the memory that has the right
  value in this slot.

  Checked claims:
  * `cleanPhase`: the loop removes the two counts, the keys and the
    signatures and releases their blocks. The copied script code and the
    result in R13 stay.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs data old out opc : Word} {E : EvalCall}
  {mine rs : List (Word × Nat)} {k n i cap room outCap keys total : Nat}
  {code last : List UInt8} {rows : List StackRow} {row : StackRow} {q g : Nat → Word} {u : State}
  {post : State → Prop} {flags : Script.Flags}

/-- The same store in two memories keeps a bound on their differences. -/
theorem _root_.BtcLean.Impl.ISA.Heap.Keeps.poke {ok : Word → Prop} {H : Heap ok}
    {a v : Word} (h : H.Keeps rs m heap) (own : H.Owned m a i) (own' : H.Owned heap a i) :
    H.Keeps rs (storeLE i m a v) (storeLE i heap a v) := by
  obtain ⟨taken, -, -⟩ := Heap.same_store (v := v) own
  obtain ⟨taken', -, -⟩ := Heap.same_store (v := v) own'
  intro x mem out
  have old := h x (taken ▸ mem) out
  refine ⟨?_, taken' ▸ old.2⟩
  simp only [storeLE]
  split
  · rfl
  · exact old.1

/-- The memory with the right stack pointer in its slot. -/
def mended (E : EvalCall) (m : Memory) : Memory := storeLE 8 m (E.sp + 160#64) E.vec

/-- The memory while the operands are removed. -/
structure Loose {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (outCap : Nat) (rows : List StackRow)
    (temp : List (Word × Nat)) (data : Word) (cap : Nat) (code : List UInt8) (opc : Word) :
    Prop where
  /-- The state of the interpreter apart from the slot. -/
  stage : Stage H S base start E mine k (mended E m) n old room last out outCap rows
    (temp ++ scriptBlocks data cap)
  /-- The copied script code. -/
  script : HeapScript m (E.sp + 1024#64) data cap code
  /-- The saved script object. -/
  saved : readLE m (E.sp + 56#64) 8 = E.script
  /-- The rule about failed signatures is off. -/
  policy : (readLE m (E.sp + 160#64) 1).truncate 8 &&& 1#8 = 0#8
  /-- The opcode. -/
  opcode : readLE m (E.sp + 180#64) 4 = opc

/-- The slots of these facts. -/
def looseSlots : List (Word × Nat) := [(56#64, 8), (160#64, 8), (180#64, 4), (1024#64, 32)]

theorem looseSlots_fit : ∀ z ∈ looseSlots, (z.1 + 65760#64).toNat + z.2 ≤ 65760 + 1856 := by
  decide

/-- A read outside the slot does not see the difference. -/
theorem mended_read {a : Word} {j : Nat} (far : Apart (E.sp + 160#64, 8) (a, j)) :
    readLE (mended E m) a j = readLE m a j :=
  storeLE_changes.read (Clear.apart (r := (a, j)) (List.forall_mem_singleton.mpr far))

variable {temp : List (Word × Nat)}

/-- The real storage is the same. -/
theorem Loose.work (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k m n old room last out outCap rows temp data cap code opc) :
    HeapWork H S base m
      (stageBlocks old room out outCap rows (temp ++ scriptBlocks data cap) ++ mine) k := by
  refine fixed.frame.changes (os := [(160#64, 8)]) h.stage.work ?_ (by decide)
  intro x out
  have := storeLE_changes (m := m) (a := E.sp + 160#64) (n := 8) (v := E.vec) x (by
    simpa [spots] using out)
  exact this.symm

/-- Steps that miss the slots keep the facts. -/
theorem Loose.step {rows' : List StackRow} {temp' : List (Word × Nat)}
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k m n old room last out outCap rows temp data cap code opc)
    (keep : H.Keeps rs m heap) (gap : ∀ r ∈ rs, ∀ z ∈ spots E.sp looseSlots, Apart r z)
    (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks data cap, Apart r b)
    (stage : Stage H S base start E mine k (mended E heap) n old room last out outCap rows'
      (temp' ++ scriptBlocks data cap)) :
    Loose H S base start E mine k heap n old room last out outCap rows' temp' data cap code
      opc := by
  have work := h.work fixed
  have slot (o : Word) (i : Nat) (mem : (o, i) ∈ looseSlots) (j : Nat) (le : j ≤ i) :
      readLE heap (E.sp + o) j = readLE m (E.sp + o) j := by
    have part : ISA.Part (E.sp + o, j) (E.sp + o, i) := .head le
    refine keep.read (work.owned (r := (E.sp + o, j)) ⟨S, List.mem_cons_self, part.trans ?_⟩)
      (Clear.apart (r := (E.sp + o, j)) fun r mem' =>
        (gap r mem' _ (List.mem_map.mpr ⟨_, mem, rfl⟩)).mono_right part)
    have fit := looseSlots_fit _ mem
    dsimp only at fit
    exact fixed.frame.slot o i fit
  refine ⟨stage, ?_, (slot 56#64 8 (by simp [looseSlots]) 8 le_rfl).trans h.saved, ?_,
    (slot 180#64 4 (by simp [looseSlots]) 4 le_rfl).trans h.opcode⟩
  · refine script_keeps work h.script (fixed.frame.slot 1024#64 32 (by decide)) (fun b mem => ?_)
      keep (fun r mem => gap r mem _
        (List.mem_map.mpr ⟨(1024#64, 32), by simp [looseSlots], rfl⟩)) gap2
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ mem)))
  · rw [slot 160#64 8 (by simp [looseSlots]) 1 (by decide)]
    exact h.policy

/-- Both memories have the slot in use. -/
theorem Loose.slotOwned (fixed : EvalFixed p H lib S base start fs E)
    {blocks : List (Word × Nat)} (work : HeapWork H S base m blocks k) :
    H.Owned m (E.sp + 160#64) 8 :=
  work.owned (r := (E.sp + 160#64, 8)) ⟨S, List.mem_cons_self, fixed.frame.slot _ _ (by decide)⟩

/-- The top element leaves the stack. Its block is not released yet. -/
theorem Loose.drop (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k m n old room last out outCap (rows ++ [row]) [] data cap
      code opc) :
    Loose H S base start E mine k (storeLE 8 m (E.vec + 8#64) (nextPlace out rows)) n old room last
      out outCap rows row.blocks data cap code opc := by
  have work := h.work fixed
  have inS : ISA.Part (E.vec + 8#64, 8) S := (vecEnd E).trans fixed.inside
  have inside : ∀ r ∈ [(E.vec + 8#64, 8)], ∃ q ∈ S :: (stageBlocks old room out outCap
      (rows ++ [row]) ([] ++ scriptBlocks data cap) ++ mine), ISA.Part r q :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, inS⟩
  have keep : H.Keeps [(E.vec + 8#64, 8)] m (storeLE 8 m (E.vec + 8#64) (nextPlace out rows)) :=
    .changes storeLE_changes fun r mem => work.owned (inside r mem)
  have work' := work.changes (storeLE_changes (v := nextPlace out rows)) inside
  have far (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) :
      Apart (E.vec + 8#64, 8) (E.sp + o, i) :=
    ((fixed.apart.mono (E.slot o i fit)).mono_right (vecEnd E)).symm
  have swap : mended E (storeLE 8 m (E.vec + 8#64) (nextPlace out rows)) =
      storeLE 8 (mended E m) (E.vec + 8#64) (nextPlace out rows) := by
    funext x
    simp only [mended, storeLE]
    split
    · next lt =>
      split
      · next lt' => exact (far 160#64 8 (by decide) x lt' lt).elim
      · rfl
    · rfl
  refine h.step fixed keep (List.forall_mem_singleton.mpr fun z mem => ?_)
    (List.forall_mem_singleton.mpr fun b mem => ?_) ?_
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact far _ _ ((by decide : ∀ z ∈ looseSlots, (z.1 + 65760#64).toNat + z.2 ≤ 67616) _ own)
  · exact ((work.away b (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (by simpa using mem))))).mono_right inS).symm
  · rw [swap]
    have := h.stage.drop (os := []) fixed (heap := storeLE 8 (mended E m) (E.vec + 8#64)
      (nextPlace out rows)) (by simpa [dropRanges, spots] using storeLE_changes) (by simp) (by simp)
      (by rw [StackReads.eight])
    simpa using this

/-- The memory with the right slot is as good for the storage. -/
private theorem mendWork (fixed : EvalFixed p H lib S base start fs E)
    {blocks : List (Word × Nat)} (work : HeapWork H S base m blocks k) :
    HeapWork H S base (mended E m) blocks k :=
  fixed.frame.changes (os := [(160#64, 8)]) work
    (by simpa [spots, mended] using storeLE_changes) (by decide)

/-- Stores below the frame keep the facts. -/
theorem Loose.stores {os : List (Word × Nat)} (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k m n old room last out outCap rows temp data cap code opc)
    (keep : Changes (spots E.sp os) m heap) (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (gap2 : ∀ o ∈ os, ∀ z ∈ looseSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Loose H S base start E mine k heap n old room last out outCap rows temp data cap code opc := by
  have work := h.work fixed
  have work' := fixed.frame.changes work keep fit
  have keeps : H.Keeps (spots E.sp os) m heap := .changes keep (fixed.frame.owned work fit)
  refine h.step fixed keeps (spots_apart gap2) (fun r mem b own => ?_)
    (h.stage.step fixed (keeps.poke (Loose.slotOwned fixed work) (Loose.slotOwned fixed work'))
      gap fit (mendWork fixed work'))
  exact ((work.away b (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ own))))).mono_right (fixed.frame.slots fit r mem)).symm

/-- The block of the element that left the stack is released. -/
private theorem Loose.destroy {a back : Word} {j : Nat}
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k u.mem n old room last out outCap rows [(a, j)] data cap code
      opc)
    (call : Calling E.sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (block : u.regs 7 = a) (count : u.regs 6 = word j)
    (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp fs g back v →
      Loose H S base start E mine k v.mem n old room last out outCap rows [] data cap code opc →
      Served p lib post v) : Served p lib post u := by
  have work0 := h.work fixed
  obtain ⟨news, trail, own⟩ := h.stage.trail
  have order : (stageBlocks old room out outCap rows ([(a, j)] ++ scriptBlocks data cap) ++
      mine).Perm
      ((a, j) :: (stageBlocks old room out outCap rows (scriptBlocks data cap) ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out outCap rows) (l₂ := scriptBlocks data cap ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append, List.nil_append] using this
  have work := work0.perm order
  have named : (a, j) ∈ stageBlocks old room out outCap rows ([(a, j)] ++ scriptBlocks data
      cap) := by
    simp [stageBlocks]
  have slot : ISA.Part (E.sp + 160#64, 8) E.range := E.slot _ _ (by decide)
  have trail1 : HeapTrail H E.ranges start u.mem news := by
    refine trail.changes (qs := [(E.sp + 160#64, 8)]) (fun x out => ?_)
      (List.forall_mem_singleton.mpr (Loose.slotOwned fixed h.stage.work))
      (List.forall_mem_singleton.mpr ⟨E.range, List.mem_cons_self, slot⟩)
    exact (storeLE_changes (m := u.mem) (a := E.sp + 160#64) (n := 8) (v := E.vec) x out).symm
  refine destroyBlock fixed.ses fixed.frame (by decide) (by decide) call df user work short trail1
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩ block count
    fun v site keep work' trail2 => next v site ?_
  have away := h.stage.away (fixed.frame.slot 18446744073709547512#64 4096 (by decide))
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  have low : ∀ z ∈ stageSlots, SlotsApart ((18446744073709547512#64 : Word), 4096) z := by decide
  have low' : ∀ z ∈ looseSlots, SlotsApart ((18446744073709547512#64 : Word), 4096) z := by decide
  have fit' : ∀ z ∈ looseSlots, (z.1 + 65760#64).toNat + z.2 ≤ 67616 := by decide
  refine h.step fixed keep (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots fit' z mem).trans fixed.frame.inside),
      spots_apart (os := [(18446744073709547512#64, 4096)]) (List.forall_mem_singleton.mpr low')⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (by simp [stageBlocks, mem]),
      List.forall_mem_singleton.mpr fun b mem => away.2 b (by simp [stageBlocks, mem])⟩)
    (h.stage.after fixed (keep.poke (Loose.slotOwned fixed work0) (Loose.slotOwned fixed work'))
      (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
        ((E.slots stageSlots_fit z mem).trans fixed.frame.inside),
        spots_apart (os := [(18446744073709547512#64, 4096)]) (List.forall_mem_singleton.mpr low)⟩)
      (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
        List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide)))⟩)
      (List.forall_mem_cons.mpr ⟨h.stage.stack.apartFront fun b mem =>
        apart b (by simp [stageBlocks, mem]), List.forall_mem_singleton.mpr away.1⟩)
      (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _
        (mem_stageBlocks mem)),
        List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem)⟩)
      (mendWork fixed (by simpa using work'))
      ⟨news, trail2.changes (qs := [(E.sp + 160#64, 8)]) storeLE_changes
        (List.forall_mem_singleton.mpr (Loose.slotOwned fixed work'))
        (List.forall_mem_singleton.mpr ⟨E.range, List.mem_cons_self, slot⟩), fun b mem => own b ?_⟩)
  simp only [stageBlocks, List.mem_append, List.nil_append] at mem ⊢
  exact mem.imp_right (Or.imp_right Or.inr)

/-- The real header of the stack. -/
private theorem Loose.header (fixed : EvalFixed p H lib S base start fs E)
    (h : Loose H S base start E mine k m n old room last out outCap rows temp data cap code opc) :
    readLE m E.vec 8 = out ∧ readLE m (E.vec + 8#64) 8 = out + word (24 * rows.length) := by
  have far : Apart (E.sp + 160#64, 8) (E.vec, 24) := fixed.apart.mono (E.slot _ _ (by decide))
  exact ⟨(mended_read (far.mono_right (.head (by decide)))).symm.trans h.stage.stack.first,
    (mended_read (far.mono_right (vecEnd E))).symm.trans h.stage.stack.last⟩

/-- The loop removes the operands. -/
private theorem cleanLoop (fixed : EvalFixed p H lib S base start fs E) :
    ∀ (total : Nat) {rows : List StackRow} {keys : Nat} {q : Nat → Word} {u : State},
    Loose H S base start E mine k u.mem n old room last out outCap rows [] data cap code opc →
    CallSite E.sp fs q (evalEntry + 16391) u → q 5 = E.sp + 1840#64 → q 13 = E.vec →
    q 15 = word (total + 1) → q 3 = word keys → keys < 64 → total + 1 < 64 →
    total + 1 < rows.length → u.regs 0 = out → u.regs 6 = out + word (24 * rows.length) →
    (∀ v g, CallSite E.sp fs g (evalEntry + 16483) v → g 5 = q 5 → g 12 = q 12 → g 13 = q 13 →
      g 14 = q 14 → v.regs 0 = out → v.regs 6 = out + word (24 * (rows.length - (total + 1))) →
      Loose H S base start E mine k v.mem n old room last out outCap
        (rows.take (rows.length - (total + 1))) [] data cap code opc → Served p lib post v) →
    Served p lib post u := by
  intro total
  induction total with
  | zero | succ total ih =>
    intro rows keys q u h site frame at_ left countAt few small some first end_ next
    obtain ⟨front, row, rfl⟩ : ∃ front row, rows = front ++ [row] := by
      rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, eq⟩
      · simp at some
      · exact ⟨front, row, eq⟩
    simp only [List.length_append, List.length_singleton] at some end_ next
    have room' := fixed.frame.room fixed.ses (by decide)
    have work := h.work fixed
    have linked := fixed.linked.work fixed.ses work
    have readVec : UserSpan p.readable E.vec 24 :=
      span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
    have writeVec : UserSpan p.writable E.vec 24 :=
      span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
    obtain ⟨header, -, most, source, away, -⟩ := h.stage.top fixed
    have far : Apart (E.sp + 160#64, 8) (nextPlace out front, 24) :=
      away.mono (E.slot _ _ (by decide))
    have begin_ := (mended_read (far.mono_right (.head (by decide)))).symm.trans header.first
    have stop_ := (mended_read (far.mono_right (ISA.Part.at_
      (s := (nextPlace out front, 24)) 16#64 8
      (show (16#64).toNat + 8 ≤ 24 by decide)))).symm.trans header.stop
    have up : nextPlace out front + 24#64 = out + word (24 * (front.length + 1)) := by
      rw [nextPlace, BitVec.add_assoc]
      exact congrArg (out + ·) (Counts.add (24 * front.length) 24)
    have differ : (nextPlace out front + 24#64 == out) = false := by
      rw [up, beq_eq_false_iff_ne]
      intro eq
      have : word (24 * (front.length + 1)) = 0 := by
        have := congrArg (· - out) eq
        simpa [BitVec.add_comm out] using this
      have := congrArg BitVec.toNat this
      rw [Counts.value (by omega)] at this
      simp at this
    have dropped := h.drop fixed
    -- What follows once the element is gone.
    have rest : ∀ v : State, CallSite E.sp fs (put q 3 (word (keys - 1))) (evalEntry + 16385) v →
        v.regs 0 = out → v.regs 6 = nextPlace out front →
        Loose H S base start E mine k v.mem n old room last out outCap front [] data cap code opc →
        Served p lib post v := by
      intro v site first end_ h
      have linked := fixed.linked.work fixed.ses (h.work fixed)
      obtain ⟨pc, r, f, m0, fs0⟩ := v
      obtain ⟨rfl, top, kept, rfl, df⟩ := site
      dsimp only at *
      have kept' := calleeSaved_all.mp kept
      simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept'
      obtain ⟨-, t, path, pc, tls, mem, fifteen, same⟩ := cleanCount (f := f) (fs := fs0) linked
        (kept'.2.2.2.2.2.trans left) (by omega) small
      have regs : ∀ j ∈ calleeSaved, t.regs j = t.regs j := fun _ _ => rfl
      have five := (same 5 (by simp)).trans kept'.2.1
      have twelve := (same 12 (by simp)).trans kept'.2.2.1
      have thirteen := (same 13 (by simp)).trans kept'.2.2.2.1
      have fourteen := (same 14 (by simp)).trans kept'.2.2.2.2.1
      have first' := (same 0 (by simp)).trans first
      have end' := (same 6 (by simp)).trans end_
      refine .code path ?_
      first
      | exact next t t.regs ⟨by simpa using pc, (same 4 (by simp)).trans top, regs, tls,
          path.direction.trans df⟩ five twelve thirteen fourteen first'
          (by simpa [nextPlace] using end') (by
            rw [mem]
            simpa using h)
      | rw [ite_eq_right (by omega)] at pc
        refine ih (by rw [mem]; exact h) ⟨pc, (same 4 (by simp)).trans top, regs, tls,
          path.direction.trans df⟩ (five.trans frame) (thirteen.trans at_) fifteen
          ((same 3 (by simp)).trans kept'.1) (by omega) (by omega) (by omega) first' end'
          fun v g site a b c d e f h => next v g site (a.trans five) (b.trans twelve)
            (c.trans thirteen) (d.trans fourteen) e ?_ ?_
        · rwa [show front.length + 1 - (total + 1 + 1) = front.length - (total + 1) by omega]
        · rw [show front.length + 1 - (total + 1 + 1) = front.length - (total + 1) by omega,
            List.take_append_of_le_length (by omega)]
          exact h
    obtain ⟨pc, r, f, m0, fs0⟩ := u
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    have kept' := calleeSaved_all.mp kept
    obtain ⟨-, t, path, heap, rfl, state⟩ := cleanStep (f := f) (fs := fs0) linked room' top
      (kept'.2.1.trans frame) h.policy (kept'.2.2.2.1.trans at_)
      (kept'.1.trans countAt) few writeVec
      first (end_.trans up.symm) differ source
      (((h.stage.topVec fixed).mono (vecEnd E)).reads) begin_ stop_
    have df1 := path.direction.trans df
    refine .code path ?_
    by_cases none : row.ptr = 0
    · rw [ite_eq_left none] at state
      obtain ⟨pc, tls, mem, first', end', three, same⟩ := state
      have empty : row.blocks = [] := by
        rw [StackRow.blocks, header.null.mpr none, scriptBlocks_none]
      rw [empty] at dropped
      refine rest t ⟨pc, (same 4 (by simp)).trans top, calleeSaved_all.mpr ⟨three, ?_, ?_, ?_, ?_,
        ?_⟩, tls, df1⟩ first' end' (mem ▸ dropped)
      · exact (same 5 (by simp)).trans kept'.2.1
      · exact (same 12 (by simp)).trans kept'.2.2.1
      · exact (same 13 (by simp)).trans kept'.2.2.2.1
      · exact (same 14 (by simp)).trans kept'.2.2.2.2.1
      · exact (same 15 (by simp)).trans kept'.2.2.2.2.2
    · rw [ite_eq_right none] at state
      obtain ⟨call, dst, count⟩ := state
      rw [StackRow.blocks, blocks_some fun eq => none (header.null.mp eq)] at dropped
      have link := link_changes call
      refine (dropped.stores fixed link (by decide) (by decide) (by decide)).destroy fixed call df1
        (by decide) dst count (lt_of_le_of_lt header.small (by decide)) fun v site h => ?_
      have linked := fixed.linked.work fixed.ses (h.work fixed)
      obtain ⟨head, end_⟩ := h.header fixed
      obtain ⟨pc, r2, f2, m2, fs2⟩ := v
      obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
      dsimp only at *
      have kept2' := calleeSaved_all.mp kept2
      simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept2'
      obtain ⟨-, w, path2, pc, tls, mem, first', end', same⟩ := cleanReload (f := f2) (fs := fs2)
        linked ((kept2'.2.2.2.1.trans kept'.2.2.2.1).trans at_) readVec head end_
      refine .code path2 (rest w ⟨pc, (same 4 (by simp)).trans top2, calleeSaved_all.mpr
        ⟨?_, ?_, ?_,
        ?_, ?_, ?_⟩, tls, path2.direction.trans df2⟩ first' end' (mem ▸ h))
      · exact (same 3 (by simp [calleeSaved])).trans kept2'.1
      · exact ((same 5 (by simp [calleeSaved])).trans kept2'.2.1).trans kept'.2.1
      · exact ((same 12 (by simp [calleeSaved])).trans kept2'.2.2.1).trans kept'.2.2.1
      · exact ((same 13 (by simp [calleeSaved])).trans kept2'.2.2.2.1).trans kept'.2.2.2.1
      · exact ((same 14 (by simp [calleeSaved])).trans kept2'.2.2.2.2.1).trans kept'.2.2.2.2.1
      · exact ((same 15 (by simp [calleeSaved])).trans kept2'.2.2.2.2.2).trans kept'.2.2.2.2.2

/-- A store of the value that is there changes nothing. -/
theorem store_same {a v : Word} (at_ : readLE m a 8 = v) : storeLE 8 m a v = m := by
  subst at_
  funext x
  simp only [storeLE]
  split
  next lt =>
    rw [readLE_byte m a le_rfl lt]
    refine congrArg m ?_
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  next => rfl

/-- The setup changes only the slot of the script object once the other slot
is mended. -/
private theorem mended_changes (vecAt : readLE m (E.sp + 160#64) 8 = E.vec)
    (keep : Changes (spots E.sp cleanSlots) m heap) :
    Changes (spots E.sp [(56#64, 8)]) m (mended E heap) := by
  intro x out
  rw [mended]
  by_cases inside : (x - (E.sp + 160#64)).toNat < 8
  · have := congrFun (store_same vecAt) x
    simp only [storeLE, inside, ↓reduceIte] at this ⊢
    exact this
  · simp only [storeLE, inside, ↓reduceIte]
    refine keep x fun r mem => ?_
    simp only [spots, cleanSlots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact out _ (by simp [spots])
    · dsimp only
      omega

/-- Slots that miss one slot. -/
theorem spots_apartOne {sp : Word} {os : List (Word × Nat)} {o : Word} {i : Nat}
    (far : ∀ z ∈ os, SlotsApart z (o, i)) : ∀ r ∈ spots sp os, Apart r (sp + o, i) := by
  intro r mem
  obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
  exact (far z own).spots

/-- The whole cleanup removes all operands but the last and keeps the answer. -/
theorem cleanPhase (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (script : HeapScript u.mem (E.sp + 1024#64) data cap code)
    (flagsArg : E.flags = Eval.Consensus.argument flags)
    (countAt : readLE u.mem (E.sp + 28#64) 4 = word keys) (few : keys < 64)
    (site : CallSite E.sp fs q (evalEntry + 16325) u) (frame : q 5 = E.sp + 1840#64)
    (twelve : q 12 = E.script) (left : q 15 = word (total + 1)) (small : total + 1 < 64)
    (some : total + 1 < rows.length) (first : u.regs 0 = out)
    (end_ : u.regs 6 = out + word (24 * rows.length))
    (next : ∀ v g, CallSite E.sp fs g (evalEntry + 16509) v → g 5 = q 5 → g 12 = q 12 →
      (g 13).truncate 8 = (q 13).truncate 8 → g 14 = q 14 → v.regs 0 = out →
      v.regs 6 = out + word (24 * (rows.length - (total + 1))) →
      Stage H S base start E mine k v.mem n old room last out outCap
        (rows.take (rows.length - (total + 1))) (scriptBlocks data cap) →
      HeapScript v.mem (E.sp + 1024#64) data cap code →
      readLE v.mem (E.sp + 180#64) 4 = readLE u.mem (E.sp + 180#64) 4 → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses stage.work
  have vecAt := stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have flagsAt := stage.cells (104#64, 4, E.flags) (by simp [EvalCall.cells])
  dsimp only at vecAt flagsAt
  rw [flagsArg] at flagsAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, pc, tls, keep, saved, policy, thirteen, twelve', three, same⟩ :=
    cleanSetup (f := f) (fs := fs0) linked room' (kept'.2.1.trans frame) vecAt flagsAt countAt few
  have work := fixed.frame.changes stage.work keep (by decide)
  have keeps : H.Keeps (spots E.sp cleanSlots) m0 t.mem :=
    .changes keep (fixed.frame.owned stage.work (by decide))
  have inside := E.slots (os := cleanSlots) (by decide)
  have loose : Loose H S base start E mine k t.mem n old room last out outCap rows [] data cap code
      (readLE m0 (E.sp + 180#64) 4) := by
    refine ⟨?_, ?_, saved.trans (kept'.2.2.1.trans twelve), policy, ?_⟩
    · exact stage.changes fixed (mended_changes vecAt keep) (by decide) (by decide)
    · refine script_keeps stage.work script (fixed.frame.slot 1024#64 32 (by decide))
        (fun b mem => ?_) keeps (spots_apartOne (by decide)) fun r mem b own => ?_
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
      · exact ((stage.work.away b (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ own)))).mono_right
            ((inside r mem).trans fixed.frame.inside)).symm
    · exact stage.opcode fixed keeps (spots_apartOne (os := cleanSlots) (by decide))
  refine .code path (cleanLoop fixed total loose (q := t.regs) ⟨pc, (same 4 (by simp)).trans top,
    fun _ _ => rfl, tls, path.direction.trans df⟩ ((same 5 (by simp)).trans (kept'.2.1.trans frame))
    thirteen ((same 15 (by simp)).trans (kept'.2.2.2.2.2.trans left)) three few small some
    ((same 0 (by simp)).trans first) ((same 6 (by simp)).trans end_)
    fun v g site five twelve2 thirteen2 fourteen2 first2 end2 loose => ?_)
  have linked := fixed.linked.work fixed.ses (loose.work fixed)
  have fits := le_trans stage.stack.fits stage.stack.small
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have kept2' := calleeSaved_all.mp kept2
  have differ : (r2 6 == r2 0) = false := by
    rw [first2, end2, beq_eq_false_iff_ne]
    intro eq
    have : word (24 * (rows.length - (total + 1))) = 0 := by
      have := congrArg (· - out) eq
      simpa [BitVec.add_comm out] using this
    have := congrArg BitVec.toNat this
    rw [Counts.value (by omega)] at this
    simp at this
    omega
  obtain ⟨-, w, path2, pc, tls, mem, twelve3, thirteen3, same3⟩ := cleanLeave (f := f2) (fs := fs2)
    linked room' (((kept2'.2.1.trans five).trans (same 5 (by simp))).trans (kept'.2.1.trans frame))
    ((kept2'.2.2.2.1.trans thirteen2).trans thirteen) differ
  have mem' : w.mem = mended E m2 := mem
  have work2 := loose.work fixed
  have keep2 : Changes (spots E.sp [(160#64, 8)]) m2 (mended E m2) := by
    simpa [spots, mended] using storeLE_changes
  refine .code path2 (next w w.regs ⟨pc, (same3 4 (by simp)).trans top2, fun _ _ => rfl, tls,
    path2.direction.trans df2⟩ ?_ ?_ ?_ ?_ ((same3 0 (by simp)).trans first2)
    ((same3 6 (by simp)).trans end2) (mem' ▸ loose.stage) ?_ ?_)
  · exact (((same3 5 (by simp)).trans kept2'.2.1).trans five).trans
      ((same 5 (by simp)).trans kept'.2.1)
  · exact twelve3.trans (loose.saved.trans twelve.symm)
  · rw [thirteen3, kept2'.2.2.1, twelve2]
    have := congrArg (BitVec.truncate 8) twelve'
    rw [kept'.2.2.2.1] at this
    simpa using this
  · exact (((same3 14 (by simp)).trans kept2'.2.2.2.2.1).trans fourteen2).trans
      ((same 14 (by simp)).trans kept'.2.2.2.2.1)
  · rw [mem']
    refine script_keeps work2 loose.script (fixed.frame.slot 1024#64 32 (by decide))
      (fun b mem => ?_) (.changes keep2 (fixed.frame.owned work2 (by decide)))
      (spots_apartOne (os := [(160#64, 8)]) (by decide)) fun r mem b own => ?_
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ mem)))
    · exact ((work2.away b (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ own))))).mono_right
          (fixed.frame.slots (os := [(160#64, 8)]) (by decide) r mem)).symm
  · rw [mem']
    exact (mended_read (SlotsApart.spots (r := (160#64, 8)) (s := (180#64, 4)) (by decide))).trans
      loose.opcode

end BtcLean.Impl.ISA.X86.Interpreter.Multi
