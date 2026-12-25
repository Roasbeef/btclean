import BtcLean.Impl.ISA.HeapNest
import BtcLean.Impl.ISA.RV64.CoreEvalCheckCall
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces
import BtcLean.Impl.ISA.ScriptStays

/-!
  # The middle of CHECKMULTISIG on RV64

  From the copy of the script code to the last signature check the handler
  does not change the script stack. The proofs of this phase count changes
  from its start. They keep the storage, the copied script code, a bound on
  the changed slots and the values of the spilled registers.

  Checked claims:
  * Steps in the allowed slots and calls that change only allowed ranges
    keep these facts.
  * `Middle.stage`: at the end of the phase the state of the interpreter is
    in place again, with the script code as a temporary block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

/-- The slots that the middle of the handler may change: the stack of the
callees, the spills and the two script objects. -/
def midSlots : List (Word × Nat) :=
  [(18446744073709485840#64, 65776), (120#64, 48), (176#64, 8), (896#64, 64)]

/-- They and the status word. -/
def midRanges (E : EvalCall) : List (Word × Nat) := (E.err, 4) :: spots E.sp midSlots

/-- A slot that keeps its value in the middle of the handler. -/
def Still (o : Word) (n : Nat) : Prop :=
  (o + 65776#64).toNat + n ≤ 67520 ∧ ∀ z ∈ midSlots, SlotsApart z (o, n)

instance (o : Word) (n : Nat) : Decidable (Still o n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The slots of a list of local variables. -/
def slotsOf (spill : List (Word × Nat × Word)) : List (Word × Nat) :=
  spill.map fun v => (v.1, v.2.1)

/-- The memory `m` in the middle of the handler. The phase started with the
memory `first`. The copied script code is `code`, `more` are other blocks of
the phase, and `spill` are the values in the frame that the code reads
later. -/
structure Middle {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (first : Memory)
    (E : EvalCall) (spill : List (Word × Nat × Word)) (k : Nat) (data : Word) (cap : Nat)
    (code : List UInt8) (more : List (Word × Nat)) (m : Memory) : Prop where
  /-- The storage. -/
  work : HeapWork H S first m (scriptBlocks data cap ++ more) k
  /-- The bound on the changes. -/
  keeps : H.Keeps (midRanges E) first m
  /-- The copied script code. -/
  script : HeapScript m (E.sp + 896#64) data cap code
  /-- The spilled values. -/
  cells : Cells m E.sp spill
  /-- They lie in the frame. -/
  fit : ∀ z ∈ slotsOf spill, (z.1 + 65776#64).toNat + z.2 ≤ 67520

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {cell data old out o : Word} {E : EvalCall}
  {mine more rest rs os : List (Word × Nat)} {k j n i cap room outCap : Nat}
  {code last : List UInt8} {rows : List StackRow} {spill other : List (Word × Nat × Word)}

/-- Registers with the same values keep the live values. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreEval.Regs.keep {vals : List (Nat × Word)}
    {r f : Nat → Word} (h : Regs vals r) (names : List Nat) (eq : vals.map Prod.fst = names)
    (same : ∀ j ∈ names, f j = r j) : Regs vals f := fun v mem =>
  (same v.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)).trans (h v mem)

/-- A call keeps live values in registers that the callee saves. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreEval.Regs.called {vals : List (Nat × Word)}
    {g : Nat → Word} {sp pc : Word} {v : State} (h : Regs vals g) (names : List Nat)
    (eq : vals.map Prod.fst = names) (own : ∀ j ∈ names, j ∈ 2 :: CoreSha.saved) (top : g 2 = sp)
    (site : CallSite sp g pc v) : Regs vals v.regs :=
  h.keep names eq fun j mem => by
    rcases List.mem_cons.mp (own j mem) with rfl | mem
    · exact site.top.trans top.symm
    · exact site.kept j mem

/-- Stores apart from local variables keep them. -/
theorem cells_apart {sp : Word} (cells : Cells m sp spill) (keep : Changes rs m heap)
    (gap : ∀ z ∈ slotsOf spill, ∀ r ∈ rs, Apart r (sp + z.1, z.2)) : Cells heap sp spill := by
  rintro ⟨o, i, x⟩ mem
  have gap := gap (o, i) (List.mem_map.mpr ⟨(o, i, x), mem, rfl⟩)
  have old : readLE m (sp + o) i = x := cells _ mem
  exact (keep.read (Clear.apart (r := (sp + o, i)) gap)).trans old

/-- The slots lie in the frame. -/
theorem midSlots_fit : ∀ o ∈ midSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
  decide

/-- All allowed ranges lie on the shared stack. -/
theorem midRanges_inside (fixed : EvalFixed p H lib S base start cell E) :
    ∀ r ∈ midRanges E, ISA.Part r S :=
  List.forall_mem_cons.mpr ⟨fixed.errInside, fun r mem =>
    (E.slots midSlots_fit r mem).trans fixed.frame.inside⟩

/-- The code may read other values from now on. -/
theorem Middle.renew (h : Middle H S first E spill k data cap code more m)
    (cells : Cells m E.sp other)
    (fit : ∀ z ∈ slotsOf other, (z.1 + 65776#64).toNat + z.2 ≤ 67520) :
    Middle H S first E other k data cap code more m := ⟨h.work, h.keeps, h.script, cells, fit⟩

/-- The spilled values are not needed any more. -/
theorem Middle.forget (h : Middle H S first E spill k data cap code more m) :
    Middle H S first E [] k data cap code more m :=
  h.renew (List.forall_mem_nil _) (List.forall_mem_nil _)

/-- Fewer requests are needed than the state allows. -/
theorem Middle.fewer (h : Middle H S first E spill (k + j) data cap code more m) :
    Middle H S first E spill k data cap code more m :=
  ⟨h.work.fewer, h.keeps, h.script, h.cells, h.fit⟩

/-- Changes apart from the spilled values keep them. -/
theorem Middle.kept (h : Middle H S first E spill k data cap code more m)
    (fixed : EvalFixed p H lib S base start cell E) (keep : H.Keeps rs m heap)
    (clear : ∀ r ∈ rs, ∀ z ∈ slotsOf spill, Apart r (E.sp + z.1, z.2)) :
    Cells heap E.sp spill := by
  rintro ⟨o, i, x⟩ mem
  have own : (o, i) ∈ slotsOf spill := List.mem_map.mpr ⟨(o, i, x), mem, rfl⟩
  have le := h.fit (o, i) own
  have part : ISA.Part (E.sp + o, i) S := (E.slot o i le).trans fixed.frame.inside
  have gap : ∀ r ∈ rs, Apart r (E.sp + o, i) := fun r mem' => clear r mem' (o, i) own
  have old : readLE m (E.sp + o) i = x := h.cells _ mem
  have owned : H.Owned m (E.sp + o) i :=
    h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, part⟩
  exact (keep.read owned (Clear.apart (r := (E.sp + o, i)) gap)).trans old

/-- What a step of the phase may change without touching the script code and
the spilled values. -/
theorem Middle.step (h : Middle H S first E spill k data cap code more m)
    (fixed : EvalFixed p H lib S base start cell E) (keep : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, (∃ q ∈ midRanges E, ISA.Part r q) ∨ ∃ b ∈ more, ISA.Part r b)
    (gap : ∀ r ∈ rs, Apart r (E.sp + 896#64, 32))
    (clear : ∀ r ∈ rs, ∀ z ∈ slotsOf spill, Apart r (E.sp + z.1, z.2))
    (work : HeapWork H S first heap (scriptBlocks data cap ++ rest) j) :
    Middle H S first E spill j data cap code rest heap := by
  refine ⟨work, h.work.beyond h.keeps keep fun r mem => (inside r mem).imp_right
    fun ⟨b, mem', part⟩ => ⟨b, List.mem_append_right _ mem', part⟩, ?_, h.kept fixed keep clear,
    h.fit⟩
  refine script_keeps h.work h.script (fixed.frame.slot 896#64 32 (by decide))
    (fun b mem => List.mem_append_left _ mem) keep gap fun r mem b own => ?_
  rcases inside r mem with ⟨q, mem', part⟩ | ⟨c, mem', part⟩
  · exact ((h.work.away b (List.mem_append_left _ own)).mono_right
      (part.trans (midRanges_inside fixed q mem'))).symm
  · exact (((List.pairwise_append.mp h.work.apart).2.2 b own c mem').mono_right part).symm

/-- Slots in the allowed ranges. -/
theorem mid_parts (inside : ∀ o ∈ os, ∃ z ∈ midSlots, (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ r ∈ spots E.sp os, ∃ q ∈ midRanges E, ISA.Part r q := fun r mem => by
  obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, mem', le⟩ := inside z own
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, mem', rfl⟩), .offsets le⟩

/-- Stores to allowed slots are such a step. -/
theorem Middle.stores (h : Middle H S first E spill k data cap code more m)
    (fixed : EvalFixed p H lib S base start cell E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (inside : ∀ o ∈ os, ∃ z ∈ midSlots, (o.1 - z.1).toNat + o.2 ≤ z.2)
    (gap : ∀ o ∈ os, SlotsApart o (896#64, 32))
    (clear : ∀ o ∈ os, ∀ z ∈ slotsOf spill, Apart (E.sp + o.1, o.2) (E.sp + z.1, z.2)) :
    Middle H S first E spill k data cap code more heap := by
  refine h.step fixed (.changes keep (fixed.frame.owned h.work fit))
    (fun r mem => .inl (mid_parts inside r mem)) (fun r mem => ?_) (fun r mem z own => ?_)
    (fixed.frame.changes h.work keep fit)
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (gap z own).spots
  · obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
    exact clear o own' z own

/-- After the phase the state of the interpreter is in place. -/
theorem Middle.stage (h : Middle H S first E spill j data cap code [] m)
    (fixed : EvalFixed p H lib S base start cell E)
    (stage : Stage H S base start E mine k first n old room last out outCap rows []) :
    Stage H S base start E mine j m n old room last out outCap rows (scriptBlocks data cap) := by
  have parts := midRanges_inside fixed
  have away (r : Word × Nat) (mem : r ∈ midRanges E) := stage.away (parts r mem)
  have work := h.work
  rw [List.append_nil] at work
  have inRange : ∀ r ∈ midRanges E, ∃ q ∈ E.ranges, ISA.Part r q :=
    List.forall_mem_cons.mpr ⟨⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩, fun r mem =>
      ⟨E.range, List.mem_cons_self, E.slots midSlots_fit r mem⟩⟩
  obtain ⟨news, trail, own⟩ := stage.trail
  refine stage.after fixed h.keeps ?_ ?_ (fun r mem => (away r mem).1)
    (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem'))
    ((stage.work.nest work).perm ?_) ⟨scriptBlocks data cap ++ news, ?_, fun b mem => ?_⟩
  · exact List.forall_mem_cons.mpr ⟨fun z mem =>
      (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm, spots_apart (by decide)⟩
  · exact List.forall_mem_cons.mpr ⟨fixed.errVec.symm, fun r mem =>
      fixed.apart.mono (E.slots midSlots_fit r mem)⟩
  · simp only [stageBlocks, List.append_nil, List.append_assoc]
    refine List.perm_append_comm_assoc _ _ _ |>.trans (.append_left _ ?_)
    exact List.perm_append_comm_assoc _ _ _
  · exact trail.nest work h.keeps fun r mem =>
      have ⟨q, mem', part⟩ := inRange r mem
      ⟨q, List.mem_append_left _ mem', part⟩
  · simp only [stageBlocks, List.mem_append] at mem own ⊢
    rcases mem with mem | mem | mem
    · exact .inr (own b (.inl mem))
    · exact .inr (own b (.inr (.inl mem)))
    · exact .inl mem

/-- What does not change during the phase. -/
structure Phase (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (first : Memory) (n : Nat) (old : Word) (room : Nat) (last : List UInt8) (out : Word)
    (outCap : Nat) (rows : List StackRow) : Prop where
  /-- The facts about the call. -/
  fixed : EvalFixed p H lib S base start cell E
  /-- The state of the interpreter at the start of the phase. -/
  stage : Stage H S base start E mine k first n old room last out outCap rows []
  /-- Tapscript has no such opcode. -/
  notTap : E.version ≠ 3#64

/-- The storage functions, the code and the stack of the phase. -/
theorem Phase.ses
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Session p H lib S first cell :=
  later h.fixed.ses h.stage.work .refl

/-- The interpreter is mapped during the phase. -/
theorem Phase.linked
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (work : HeapWork H S first m more j) : Linked p m :=
  (h.fixed.linked.work h.fixed.ses h.stage.work).work h.ses work

/-- The body can use its stack range. -/
theorem Phase.area
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Room p 65776 1744 0 E.sp := h.fixed.frame.room h.fixed.ses

/-- The header of the script stack can be read. -/
theorem Phase.readVec
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows) :
    Span p.readable E.vec 24 :=
  span_part h.fixed.ses.read h.fixed.inside ⟨_, h.fixed.ses.last⟩

/-- A slot that no step of the middle changes keeps its value. -/
theorem Phase.slot
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) (still : Still o i) :
    readLE m (E.sp + o) i = readLE first (E.sp + o) i := by
  refine keeps.read
    (fun x lt => h.stage.work.stack.hit (h.fixed.frame.slot o i still.1 _ (hits_offset lt)))
    (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr ⟨?_, fun r mem => ?_⟩))
  · exact ((h.fixed.errApart.mono (E.slot o i still.1))).symm
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (still.2 z own).spots

/-- The header of the script stack keeps its value. -/
theorem Phase.header
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) :
    readLE m E.vec 8 = out ∧ readLE m (E.vec + 8#64) 8 = out + word (24 * rows.length) := by
  have own : H.Owned first E.vec 24 :=
    h.stage.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, h.fixed.inside⟩
  have clear : Clear (midRanges E) E.vec 24 := Clear.apart (r := (E.vec, 24))
    (List.forall_mem_cons.mpr ⟨h.fixed.errVec.symm, fun r mem =>
      h.fixed.apart.mono (E.slots midSlots_fit r mem)⟩)
  have clear0 : Clear (midRanges E) E.vec 8 := by simpa using clear.field 0 8 (by decide)
  exact ⟨(keeps.read (own.head 8 (by decide)) clear0).trans h.stage.stack.first,
    (keeps.read (own.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans
      h.stage.stack.last⟩

/-- A constant local variable keeps its value. -/
theorem Phase.constant
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E) first m) {v : Word}
    (still : Still o i) (mem : (o, i, v) ∈ E.cells) : readLE m (E.sp + o) i = v :=
  (h.slot keeps still).trans (h.stage.cells _ mem)

/-- Every element of the stack is an operand of the phase. -/
theorem Phase.operand
    (h : Phase p H lib S base start cell E mine k first n old room last out outCap rows)
    (lt : i < rows.length) :
    Operand p H S first (out + word (24 * i)) rows[i].ptr rows[i].bytes :=
  h.stage.operand h.fixed lt .refl

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
