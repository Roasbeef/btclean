import BtcLean.Impl.ISA.HeapNest
import BtcLean.Impl.ISA.ScriptStays
import BtcLean.Impl.ISA.X86.CheckSigStorage
import BtcLean.Impl.ISA.X86.InterpreterCheckCall
import BtcLean.Impl.ISA.X86.InterpreterSite
import BtcLean.Impl.ISA.X86.InterpreterStage

/-!
  # The middle of CHECKMULTISIG on x86-64

  From the copy of the script code to the last signature check the handler
  does not change the script stack. The proofs of this phase count changes
  from its start. They keep only the storage, the copied script code and a
  bound on the changed slots.

  Checked claims:
  * Steps in the allowed slots and calls that change only allowed ranges
    keep these facts.
  * `Middle.stage`: at the end of the phase the state of the interpreter is
    in place again, with the script code as a temporary block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The slots that the middle of the handler may change: the stack of the
callees, the spills and the two script objects. Only the matching loop
(`wide`) changes the two counters. -/
def midSlots (wide : Bool) : List (Word × Nat) :=
  [(18446744073709485856#64, 65760), (8#64, 16), (32#64, 8), (1024#64, 64)] ++
    if wide then [(48#64, 4), (56#64, 4)] else []

/-- They and the status word. -/
def midRanges (E : EvalCall) (wide : Bool) : List (Word × Nat) :=
  (E.err, 4) :: spots E.sp (midSlots wide)

/-- A slot that keeps its value in the middle of the handler. -/
def Still (o : Word) (n : Nat) : Prop :=
  (o + 65760#64).toNat + n ≤ 67616 ∧ ∀ z ∈ midSlots true, SlotsApart z (o, n)

instance (o : Word) (n : Nat) : Decidable (Still o n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The memory `m` in the middle of the handler. The phase started with the
memory `first`. The copied script code is `code`, and `more` are other
blocks of the phase. -/
structure Middle {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (first : Memory)
    (E : EvalCall) (wide : Bool) (k : Nat) (data : Word) (cap : Nat) (code : List UInt8)
    (more : List (Word × Nat)) (m : Memory) : Prop where
  /-- The storage. -/
  work : HeapWork H S first m (scriptBlocks data cap ++ more) k
  /-- The bound on the changes. -/
  keeps : H.Keeps (midRanges E wide) first m
  /-- The copied script code. -/
  script : HeapScript m (E.sp + 1024#64) data cap code

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {fs data old out o : Word} {E : EvalCall}
  {mine more rest rs os : List (Word × Nat)} {k j n i cap room outCap : Nat}
  {code last : List UInt8}
  {rows : List StackRow} {wide : Bool}

/-- The slots lie in the frame. -/
theorem midSlots_fit : ∀ o ∈ midSlots wide, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
  cases wide <;> decide

/-- The matching loop may change all of them. -/
theorem midSlots_wide : ∀ o ∈ midSlots wide, o ∈ midSlots true := by
  cases wide <;> decide

/-- All allowed ranges lie on the shared stack. -/
theorem midRanges_inside (fixed : EvalFixed p H lib S base start fs E) :
    ∀ r ∈ midRanges E wide, Part r S :=
  List.forall_mem_cons.mpr ⟨fixed.errInside, fun r mem =>
    (E.slots midSlots_fit r mem).trans fixed.frame.inside⟩

/-- What a step of the phase may change without touching the script code. -/
theorem Middle.step (h : Middle H S first E wide k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, (∃ q ∈ midRanges E wide, Part r q) ∨ ∃ b ∈ more, Part r b)
    (gap : ∀ r ∈ rs, Apart r (E.sp + 1024#64, 32))
    (work : HeapWork H S first heap (scriptBlocks data cap ++ rest) j) :
    Middle H S first E wide j data cap code rest heap := by
  refine ⟨work, h.work.beyond h.keeps keep fun r mem => (inside r mem).imp_right
    fun ⟨b, mem', part⟩ => ⟨b, List.mem_append_right _ mem', part⟩, ?_⟩
  refine script_keeps h.work h.script (fixed.frame.slot 1024#64 32 (by decide))
    (fun b mem => List.mem_append_left _ mem) keep gap fun r mem b own => ?_
  rcases inside r mem with ⟨q, mem', part⟩ | ⟨c, mem', part⟩
  · exact ((h.work.away b (List.mem_append_left _ own)).mono_right
      (part.trans (midRanges_inside fixed q mem'))).symm
  · exact (((List.pairwise_append.mp h.work.apart).2.2 b own c mem').mono_right part).symm

/-- The matching loop starts with the memory of the steps before it. -/
theorem Middle.widen (h : Middle H S first E wide k data cap code more m) :
    Middle H S first E true k data cap code more m := by
  refine ⟨h.work, h.keeps.parts fun r mem => ?_, h.script⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, List.mem_cons_self, .refl⟩
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, midSlots_wide z own, rfl⟩), .refl⟩

/-- Fewer requests are needed than the state allows. -/
theorem Middle.fewer (h : Middle H S first E wide (k + j) data cap code more m) :
    Middle H S first E wide k data cap code more m := ⟨h.work.fewer, h.keeps, h.script⟩

/-- Stores to allowed slots are such a step. -/
theorem Middle.stores (h : Middle H S first E wide k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (inside : ∀ o ∈ os, ∃ z ∈ midSlots wide, (o.1 - z.1).toNat + o.2 ≤ z.2)
    (gap : ∀ o ∈ os, SlotsApart o (1024#64, 32)) :
    Middle H S first E wide k data cap code more heap := by
  refine h.step fixed (.changes keep (fixed.frame.owned h.work fit)) (fun r mem => .inl ?_)
    (fun r mem => ?_) (fixed.frame.changes h.work keep fit)
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, mem', le⟩ := inside z own
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, mem', rfl⟩), .offsets le⟩
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (gap z own).spots

/-- After the phase the state of the interpreter is in place. -/
theorem Middle.stage (h : Middle H S first E wide j data cap code [] m)
    (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine k first n old room last out outCap rows []) :
    Stage H S base start E mine j m n old room last out outCap rows (scriptBlocks data cap) := by
  have parts := midRanges_inside (wide := wide) fixed
  have away (r : Word × Nat) (mem : r ∈ midRanges E wide) := stage.away (parts r mem)
  have work := h.work
  rw [List.append_nil] at work
  have inRange : ∀ r ∈ midRanges E wide, ∃ q ∈ E.ranges, Part r q :=
    List.forall_mem_cons.mpr ⟨⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩, fun r mem =>
      ⟨E.range, List.mem_cons_self, E.slots midSlots_fit r mem⟩⟩
  obtain ⟨news, trail, own⟩ := stage.trail
  refine stage.after fixed h.keeps ?_ ?_ (fun r mem => (away r mem).1)
    (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem'))
    ((stage.work.nest work).perm ?_) ⟨scriptBlocks data cap ++ news, ?_, fun b mem => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨fun z mem =>
      (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm, spots_apart ?_⟩
    cases wide <;> decide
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
    (base start : Memory) (fs : Word) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (first : Memory) (n : Nat) (old : Word) (room : Nat) (last : List UInt8) (out : Word)
    (outCap : Nat) (rows : List StackRow) : Prop where
  /-- The facts about the call. -/
  fixed : EvalFixed p H lib S base start fs E
  /-- The state of the interpreter at the start of the phase. -/
  stage : Stage H S base start E mine k first n old room last out outCap rows []
  /-- Tapscript has no such opcode. -/
  notTap : E.version ≠ 3#64

/-- The storage functions, the code and the stack of the phase. -/
theorem Phase.ses
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows) :
    Session p H lib S first fs := by
  have ses := h.fixed.ses
  exact ⟨ses.cover, ses.code h.stage.work, ses.read, ses.write, ses.tls,
    fun i lt => h.stage.work.old (ses.guard i lt), ses.away⟩

/-- The interpreter is mapped during the phase. -/
theorem Phase.linked
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (work : HeapWork H S first m more j) : Linked p m :=
  (h.fixed.linked.work h.fixed.ses h.stage.work).work h.ses work

/-- A slot outside the allowed ones keeps its value. -/
theorem Phase.quiet
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E wide) first m) (fit : (o + 65760#64).toNat + i ≤ 67616)
    (gap : ∀ z ∈ midSlots wide, SlotsApart z (o, i)) :
    readLE m (E.sp + o) i = readLE first (E.sp + o) i := by
  refine keeps.read
    (fun x lt => h.stage.work.stack.hit (h.fixed.frame.slot o i fit _ (hits_offset lt)))
    (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr ⟨?_, fun r mem => ?_⟩))
  · exact ((h.fixed.errApart.mono (E.slot o i fit))).symm
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (gap z own).spots

/-- So does a slot that no step of the middle changes. -/
theorem Phase.slot
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E wide) first m) (still : Still o i) :
    readLE m (E.sp + o) i = readLE first (E.sp + o) i :=
  h.quiet keeps still.1 fun z mem => still.2 z (midSlots_wide z mem)

/-- The header of the script stack keeps its value. -/
theorem Phase.header
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E wide) first m) :
    readLE m E.vec 8 = out ∧ readLE m (E.vec + 8#64) 8 = out + word (24 * rows.length) := by
  have own : H.Owned first E.vec 24 :=
    h.stage.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, h.fixed.inside⟩
  have clear : Clear (midRanges E wide) E.vec 24 := Clear.apart (r := (E.vec, 24))
    (List.forall_mem_cons.mpr ⟨h.fixed.errVec.symm, fun r mem =>
      h.fixed.apart.mono (E.slots midSlots_fit r mem)⟩)
  have clear0 : Clear (midRanges E wide) E.vec 8 := by simpa using clear.field 0 8 (by decide)
  exact ⟨(keeps.read (own.head 8 (by decide)) clear0).trans h.stage.stack.first,
    (keeps.read (own.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans
      h.stage.stack.last⟩

/-- A constant local variable keeps its value. -/
theorem Phase.cell
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (keeps : H.Keeps (midRanges E wide) first m) {v : Word}
    (still : Still o i) (mem : (o, i, v) ∈ E.cells) : readLE m (E.sp + o) i = v :=
  (h.slot keeps still).trans (h.stage.cells _ mem)

/-- Every element of the stack is an operand of the phase. -/
theorem Phase.operand
    (h : Phase p H lib S base start fs E mine k first n old room last out outCap rows)
    (lt : i < rows.length) :
    CheckSig.Operand p H S first (out + word (24 * i)) rows[i].ptr rows[i].bytes :=
  h.stage.operand h.fixed lt .refl

end BtcLean.Impl.ISA.X86.Interpreter.Multi
