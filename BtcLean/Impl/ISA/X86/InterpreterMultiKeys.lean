import BtcLean.Impl.ISA.X86.InterpreterCounted
import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterHelperNumberCall
import BtcLean.Impl.ISA.X86.InterpreterMultiClean
import BtcLean.Impl.ISA.X86.InterpreterMultiKeysCode

/-!
  # The number of keys of CHECKMULTISIG on x86-64

  Checked claims:
  * `keysRead`: an empty stack is an error. Otherwise the top element is read
    as a number.
  * `keysTest`: the number is at most 20, the opcode count grows by it and
    stays at most 201, and the stack has the number of signatures below the
    keys. Each failure has its own status. Then this element is read.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ScriptNum.read)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room outCap : Nat} {last : List UInt8}
  {rows : List StackRow} {q : Nat → Word} {u t : State} {post : State → Prop} {v : Int}

/-- The error exits find their pointers in the frame. -/
theorem _root_.BtcLean.Impl.ISA.X86.Interpreter.Stage.countExits
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out outCap rows temp) :
    Exits p m E.sp E.err E.altFirst E.altLast where
  errAt := h.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
  some := fixed.errSome
  write := err_write fixed
  far := fixed.errApart.symm.reads
  altAt := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  altEndAt := h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])

/-- An error of a count leads to the exit. -/
theorem fellPhase {c : Nat} (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k heap n old room last out outCap rows [])
    (fell : Fell fs E.sp E.script E.altFirst E.altLast (storeLE 4 heap E.err (word c)) t)
    (df : t.directionFlag = false) (small : c < 2 ^ 32)
    (next : Failing p H lib post S base start fs E mine k c) : Served p lib post t :=
  next.next (j := 0) fixed h fell df small

/-- The top element is read as the number of keys. -/
theorem keysRead (helpers : StackHelpers p base) (fixed : EvalFixed p H lib S base start fs E)
    (legacy : E.version = 0 ∨ E.version = 1)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows [])
    (site : EvalSite fs E (evalEntry + 3502) u)
    (empty : rows = [] → Failing p H lib post S base start fs E mine k 17)
    (next : ∀ some : 0 < rows.length, ∃ v,
      ScriptNum.read false 4 (rows[rows.length - 1]'(by omega)).bytes = .some v ∧
      ∀ w, CallSite E.sp fs (put u.regs 3 0) (evalEntry + 3591) w →
        readLE w.mem (E.sp + 272#64) 8 = BitVec.ofInt 64 v →
        readLE w.mem (E.sp + 180#64) 4 = readLE u.mem (E.sp + 180#64) 4 →
        Stage H S base start E mine k w.mem n old room last out outCap rows [] →
        Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have small := le_trans h.stack.fits h.stack.small
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have versionAt := h.cells (168#64, 4, E.version) (by simp [EvalCall.cells])
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have minimal := h.cells (67#64, 1, 0) (by simp [EvalCall.cells])
  have out_ := h.countExits fixed
  have first := h.stack.first
  have last_ := h.stack.last
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, heap, keep, state⟩ := enter (f := f) (fs := fs0) linked room' top frame
    versionAt legacy vecAt readVec first last_ (by omega) minimal out_
  have df1 := path.direction.trans df
  have stage := h.changes fixed keep (by decide) (by decide)
  refine .code path ?_
  by_cases none : rows.length = 0
  · rw [ite_eq_left none, script] at state
    exact fellPhase fixed stage state df1 (by decide) (empty (List.length_eq_zero_iff.mp none))
  rw [ite_eq_right none] at state
  obtain ⟨call, a7, a6, a2, a1⟩ := state
  obtain ⟨v, number, next⟩ := next (by omega)
  have link := link_changes call
  refine (stage.changes fixed link (by decide) (by decide)).numberCall helpers fixed call df1
    (by decide) (by decide) (by decide) a7 (by omega) a6 a2 a1 (by decide) number
    fun w site value same stage => next w site value ?_ stage
  exact (same 180#64 4 (by decide) (by decide)).trans ((link.read (Clear.apart
    (r := (E.sp + 180#64, 4)) (spots_apartOne (by decide)))).trans (keep.read (Clear.apart
      (r := (E.sp + 180#64, 4)) (spots_apartOne (by decide)))))

/-- A bad number of keys is larger than 20 as an unsigned number too. -/
theorem outOfRange {b : Nat} (bound : v.natAbs < 2 ^ 31) (small : b < 2 ^ 31)
    (bad : v < 0 ∨ (b : Int) < v) : b < (BitVec.ofInt 64 v).toNat := by
  rw [BitVec.toNat_ofInt]
  omega

/-- A number of at most four bytes is small. -/
theorem number_small {bytes : List UInt8} (h : ScriptNum.read false 4 bytes = some v) :
    v.natAbs < 2 ^ 31 := by
  obtain ⟨few, rfl⟩ := read_some h
  have bound := Script.ScriptNum.abs_decode_lt few
  rw [abs_lt] at bound
  norm_num at bound
  omega

/-- The number of keys is tested, and the number of signatures is read. -/
theorem keysTest (helpers : StackHelpers p base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows [])
    (site : CallSite E.sp fs q (evalEntry + 3591) u) (frame : q 5 = E.sp + 1840#64)
    (script : q 12 = E.script) (zero : q 3 = 0) (counted : n ≤ 201)
    (value : readLE u.mem (E.sp + 272#64) 8 = BitVec.ofInt 64 v) (bound : v.natAbs < 2 ^ 31)
    (bad : v < 0 ∨ 20 < v → Failing p H lib post S base start fs E mine k 9)
    (next : ∀ keys : Nat, v = keys → keys ≤ 20 →
      (201 < n + keys → Failing p H lib post S base start fs E mine k 6) ∧
      (n + keys ≤ 201 → rows.length < keys + 2 →
        Failing p H lib post S base start fs E mine k 17) ∧
      ∀ _ : n + keys ≤ 201, ∀ enough : keys + 2 ≤ rows.length, ∃ i,
        ScriptNum.read false 4 (rows[rows.length - (keys + 2)]'(by omega)).bytes = some i ∧
        ∀ w, CallSite E.sp fs (put q 15 (word keys)) (evalEntry + 15871) w →
          readLE w.mem (E.sp + 280#64) 8 = BitVec.ofInt 64 i →
          readLE w.mem (E.sp + 28#64) 4 = word (keys + 2) →
          readLE w.mem (E.sp + 44#64) 4 = word keys →
          readLE w.mem (E.sp + 180#64) 4 = readLE u.mem (E.sp + 180#64) 4 →
          Stage H S base start E mine k w.mem (n + keys) old room last out outCap rows [] →
          Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have small := le_trans h.stack.fits h.stack.small
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have out_ := h.countExits fixed
  have first := h.stack.first
  have last_ := h.stack.last
  have ops := h.count
  have kept := calleeSaved_all.mp site.kept
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, whole, rfl, df⟩ := site
  dsimp only at *
  by_cases range : v < 0 ∨ 20 < v
  · obtain ⟨-, t, path, heap, keep, state⟩ := keysBad (f := f) (fs := fs0) linked room' top
      (kept.2.1.trans frame) value (outOfRange bound (by decide) range) out_
    rw [kept.2.2.1.trans script] at state
    exact .code path (fellPhase fixed (h.changes fixed keep (by decide) (by decide)) state
      (path.direction.trans df) (by decide) (bad range))
  obtain ⟨keys, rfl⟩ : ∃ keys : Nat, v = keys := ⟨v.toNat, by omega⟩
  have few : keys ≤ 20 := by omega
  obtain ⟨many, deep, next⟩ := next keys rfl few
  rw [BitVec.ofInt_natCast] at value
  obtain ⟨-, t, path, heap, keep, ops', state⟩ := keysGood (f := f) (fs := fs0) linked room' top
    (kept.2.1.trans frame) (kept.1.trans zero) value few ops counted vecAt readVec first last_
    (by omega) fixed.apart.reads out_
  rw [kept.2.2.1.trans script] at state
  have df1 := path.direction.trans df
  -- the new count of opcodes
  have stage : Stage H S base start E mine k heap (n + keys) old room last out outCap rows [] := by
    have order : Changes (spots E.sp ((100#64, 4) :: [(28#64, 4), (44#64, 4), (56#64, 8)])) m0
        heap := keep.mono (by simp only [spots, keySlots]; simp)
    obtain ⟨mid, one, two⟩ := Changes.last order
    exact (h.changes fixed one (by decide) (by decide)).recount fixed two ops'
  refine .code path ?_
  by_cases over : 201 < n + keys
  · rw [ite_eq_left over] at state
    exact fellPhase fixed stage state df1 (by decide) (many over)
  rw [ite_eq_right over] at state
  by_cases missing : rows.length < keys + 2
  · rw [ite_eq_left missing] at state
    exact fellPhase fixed stage state df1 (by decide) (deep (by omega) missing)
  rw [ite_eq_right missing] at state
  obtain ⟨dropAt, keysAt, call, a7, a6, a2, a1⟩ := state
  obtain ⟨i, number, next⟩ := next (by omega) (by omega)
  have link := link_changes call
  have above (o : Word) (i : Nat) (up : Above o i) (far : SlotsApart (280#64, 8) (o, i))
      {w : State} (same : ∀ o' i, Above o' i → SlotsApart (280#64, 8) (o', i) →
        readLE w.mem (E.sp + o') i = readLE t.mem (E.sp + o') i) :
      readLE w.mem (E.sp + o) i = readLE heap (E.sp + o) i :=
    (same o i up far).trans (link.read (up.clear (by decide)))
  refine (stage.changes fixed link (by decide) (by decide)).numberCall helpers fixed call df1
    (by decide) (by decide) (by decide) a7 (by omega) a6 a2 a1 (by decide) number
    fun w site value same stage => next w ⟨site.pc, site.top,
      fun j mem => (site.kept j mem).trans ?_, site.tls, site.direction⟩ value
      ((above _ _ (by decide) (by decide) same).trans dropAt)
      ((above _ _ (by decide) (by decide) same).trans keysAt)
      ((above _ _ (by decide) (by decide) same).trans (keep.read (Clear.apart
        (r := (E.sp + 180#64, 4)) (spots_apartOne (by decide))))) stage
  by_cases eq : j = 15
  · simp [put_apply, eq]
  · simp only [put_apply, eq, ↓reduceIte]
    exact whole j mem

end BtcLean.Impl.ISA.X86.Interpreter.Multi
