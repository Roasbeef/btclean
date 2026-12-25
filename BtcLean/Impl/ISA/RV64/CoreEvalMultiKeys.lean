import BtcLean.Impl.ISA.RV64.CoreEvalCounted
import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreEvalMultiKeysCode

/-!
  # The number of keys of CHECKMULTISIG on RV64

  Checked claims:
  * `keysRead`: an empty stack is an error. Otherwise the top element is read
    as a number.
  * `keysTest`: the number is at most 20, the opcode count grows by it and
    stays at most 201, and the stack has the number of signatures below the
    keys. Each failure has its own status. Then this element is read.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptNum.read)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out : Word} {E : EvalCall} {mine temp : List (Word × Nat)}
  {k n room outCap : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop} {v : Int}

/-- The error exits find their pointers in the frame. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CoreEval.Stage.exits
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out outCap rows temp) :
    Exits p m E.sp E.err E.altFirst E.altLast where
  some := fixed.errSome
  write := err_write fixed
  altAt := h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  altEndAt := h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])

/-- The two registers of the interpreter that the start of the handler
uses. -/
def startExtra : List (Nat × Word) := [(8, 1), (20, third)]

theorem startExtra_saved : ∀ v ∈ startExtra, v.1 ∈ saved := by simp [startExtra, saved]

/-- The top element is read as the number of keys. -/
theorem keysRead (helpers : StackHelpers p base) (fixed : EvalFixed p H lib S base start cell E)
    (legacy : E.version = 0 ∨ E.version = 1)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows [])
    (site : EvalSite E (evalEntry + 2060) u) (one : u.regs 8 = 1)
    (empty : rows = [] → Failing p H lib post S base start E mine k 17)
    (next : ∀ some : 0 < rows.length, ∃ v,
      ScriptNum.read false 4 (rows[rows.length - 1]'(by omega)).bytes = .some v ∧
      ∀ w, w.pc = evalEntry + 2114 → EvalHold E w.regs → Regs startExtra w.regs →
        readLE w.mem (E.sp + 296#64) 8 = BitVec.ofInt 64 v →
        readLE w.mem (E.sp + 204#64) 4 = readLE u.mem (E.sp + 204#64) 4 →
        Stage H S base start E mine k w.mem n old room last out outCap rows [] →
        Served p lib post w) : Served p lib post u := by
  have small := le_trans h.stack.fits h.stack.small
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨pc, hold⟩ := site
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, -⟩ := hold.all
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, state⟩ := enter (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) r2 r9 r19 r21 legacy readVec fixed.vecEven h.stack.first
    h.stack.last (by omega) (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
    (fixed.third.now h.work) fixed.third.read (h.exits fixed)
  refine .code path ?_
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at state
    exact (empty (List.length_eq_zero_iff.mp none)).next (j := 0) fixed h hold state (by decide)
  rw [ite_eq_right none] at state
  obtain ⟨call, a0, a1, a2, a3⟩ := state
  obtain ⟨v, number, next⟩ := next (by omega)
  have kept (j : Nat) (own : j ∈ saved) : t.regs j = put r 20 third j := call.kept j own
  have mem := call.mem
  rw [← mem] at h next
  refine h.numberCall (vals := startExtra) helpers fixed call.pc call.link (by decide) (by decide)
    (by decide) (by decide) a0 (by omega) a1 a2 a3 (by decide) (hold.keep fun j own => ?_) ?_
    startExtra_saved number fun w pc hold extra value same stage => next w pc hold extra value
      (same _ _ (by decide) (by decide)) stage
  · simp only [evalKept, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | own
    · exact call.top.trans r2.symm
    · rw [kept j ((by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ∈ saved) j
        (by simpa using own))]
      have : j ≠ 20 := (by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ≠ 20) j
        (by simpa using own)
      simp only [put_apply, this, ↓reduceIte, ite_self]
  · refine List.forall_mem_cons.mpr ⟨(kept 8 (by decide)).trans ?_,
      List.forall_mem_singleton.mpr ((kept 20 (by decide)).trans rfl)⟩
    simpa [put_apply] using one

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
theorem keysTest (helpers : StackHelpers p base) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows [])
    (pc : u.pc = evalEntry + 2114) (hold : EvalHold E u.regs) (extra : Regs startExtra u.regs)
    (counted : n ≤ 201) (value : readLE u.mem (E.sp + 296#64) 8 = BitVec.ofInt 64 v)
    (bound : v.natAbs < 2 ^ 31)
    (bad : v < 0 ∨ 20 < v → Failing p H lib post S base start E mine k 9)
    (next : ∀ keys : Nat, v = keys → keys ≤ 20 →
      (201 < n + keys → Failing p H lib post S base start E mine k 6) ∧
      (n + keys ≤ 201 → rows.length < keys + 2 →
        Failing p H lib post S base start E mine k 17) ∧
      ∀ _ : n + keys ≤ 201, ∀ enough : keys + 2 ≤ rows.length, ∃ i,
        ScriptNum.read false 4 (rows[rows.length - (keys + 2)]'(by omega)).bytes = some i ∧
        ∀ w, w.pc = evalEntry + 10410 → EvalHold E w.regs → Regs startExtra w.regs →
          readLE w.mem (E.sp + 304#64) 8 = BitVec.ofInt 64 i →
          readLE w.mem (E.sp + 168#64) 8 = word (keys + 2) →
          readLE w.mem (E.sp + 120#64) 8 = word keys →
          readLE w.mem (E.sp + 204#64) 4 = readLE u.mem (E.sp + 204#64) 4 →
          Stage H S base start E mine k w.mem (n + keys) old room last out outCap rows [] →
          Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have small := le_trans h.stack.fits h.stack.small
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have ops := h.count
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, -⟩ := hold.all
  have r20 : u.regs 20 = third := extra (20, third) (.tail _ (.head _))
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  by_cases range : v < 0 ∨ 20 < v
  · obtain ⟨t, path, heap, keep, state⟩ := keysBad (fixed.linked.work fixed.ses h.work) room' r2 r19
      value (outOfRange bound (by decide) range) (h.exits fixed)
    exact .code path ((bad range).next (j := 0) fixed (h.changes fixed keep (by decide) (by decide))
      hold state (by decide))
  obtain ⟨keys, rfl⟩ : ∃ keys : Nat, v = keys := ⟨v.toNat, by omega⟩
  have few : keys ≤ 20 := by omega
  obtain ⟨many, deep, next⟩ := next keys rfl few
  rw [BitVec.ofInt_natCast] at value
  obtain ⟨t, path, heap, keep, ops', state⟩ := keysGood (fixed.linked.work fixed.ses h.work) room'
    r2 r9 r19 r20 value few ops counted readVec fixed.vecEven h.stack.first h.stack.last (by omega)
    fixed.apart.reads (h.cells (104#64, 8, 0) (by simp [EvalCall.cells])) (h.exits fixed)
  -- the new count of opcodes
  have stage : Stage H S base start E mine k heap (n + keys) old room last out outCap rows [] := by
    have order : Changes (spots E.sp ((72#64, 8) :: [(120#64, 8), (168#64, 8)])) m0 heap := keep
    obtain ⟨mid, one, two⟩ := Changes.last order
    exact (h.changes fixed one (by decide) (by decide)).recount fixed two ops'
  refine .code path ?_
  by_cases over : 201 < n + keys
  · rw [ite_eq_left over] at state
    exact (many over).next (j := 0) fixed stage hold state (by decide)
  rw [ite_eq_right over] at state
  by_cases missing : rows.length < keys + 2
  · rw [ite_eq_left missing] at state
    exact (deep (by omega) missing).next (j := 0) fixed stage hold state (by decide)
  rw [ite_eq_right missing] at state
  obtain ⟨dropAt, keysAt, call, a0, a1, a2, a3⟩ := state
  obtain ⟨i, number, next⟩ := next (by omega) (by omega)
  have mem := call.mem
  have code : readLE heap (E.sp + 204#64) 4 = readLE m0 (E.sp + 204#64) 4 :=
    keep.read (Clear.apart (r := (E.sp + 204#64, 4)) (List.forall_mem_map.mpr fun o mem =>
      SlotsApart.spots (s := (204#64, 4)) ((by decide : ∀ o ∈ keySlots,
        SlotsApart o (204#64, 4)) o mem)))
  rw [← mem] at stage dropAt keysAt code
  refine stage.numberCall (vals := startExtra) helpers fixed call.pc call.link (by decide)
    (by decide) (by decide) (by decide) a0 (by omega) a1 a2 a3 (by decide)
    (hold.keep fun j own => ?_)
    (fun v own => (call.kept v.1 (startExtra_saved v own)).trans (extra v own)) startExtra_saved
    number fun w pc hold extra value same stage => next w pc hold extra value
      ((same _ _ (by decide) (by decide)).trans dropAt)
      ((same _ _ (by decide) (by decide)).trans keysAt)
      ((same _ _ (by decide) (by decide)).trans code) stage
  simp only [evalKept, List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | own
  · exact call.top.trans r2.symm
  · exact call.kept j ((by decide : ∀ j ∈ [3, 4, 9, 18, 19, 21, 22, 23, 24, 27], j ∈ saved) j
      (by simpa using own))

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
