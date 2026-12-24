import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteSkip
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReader

/-!
  # Reading the next opcode of any script code

  After the comparisons the scan calls GetScriptOp on the remaining
  bytes. The call passes the end of the script code, which depends on
  its storage.

  Checked claims:
  * The reader receives exactly the unread suffix.
  * Its result agrees with the token parser, and only the cursor changes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable readable writable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch DeleteLive DeleteSaved codeObject codeBuffer codeData
  codeCount readArea readArea_fields readerFrame checkFrame writableAt)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size cursor len removed : Nat}
  {script code pattern kept : List UInt8} {data : Word} {s t : State}

/-- The arguments of the reader: the cursor, the end of the script
code, the opcode slot and no data output. -/
def ReaderCall (q : Nat → Word) (size : Nat) : Prop :=
  q 1 = coreRV64FindAndDeleteBase + 308 ∧ q 2 = deleteFrame ∧ q 10 = deleteFrame + 64 ∧
    q 11 = codeAt size size ∧ q 12 = deleteFrame + 60 ∧ q 13 = 0

theorem ReaderCall.area (h : ReaderCall q size) : GetOp.area q = readArea := by
  rw [GetOp.area, h.2.1, h.2.2.1, h.2.2.2.2.1]
  rfl

/-- The scan reloads the end of the script code from its object. -/
theorem askReader
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size cursor len removed)
    (iter : readLE m (deleteFrame + 0) 8 = deleteFrame + 64)
    (count : readLE m (codeObject + 28) 4 = word (codeCount size))
    (ptr : 28 < size → readLE m codeObject 8 = codeBuffer) (bound : size ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 282, q, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ReaderCall t.regs size ∧
      Regs r t.regs size cursor len removed ∧ t.regs 9 = q 9 ∧ t.regs 18 = q 18 ∧ t.mem = m) := by
  obtain ⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩ := regs
  rw [show deleteFrame + 0 = deleteFrame from by decide] at iter
  have object : checkFrame + 56 = codeObject := rfl
  rw [object] at obj
  have total : codeCount size < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  have value : (word (codeCount size)).toNat = codeCount size := word_toNat (by omega)
  rv_window mapped ex
  rw [obj, count, cap, Tokenizer.extend_small total, value, show (28 : Word).toNat = 28 from rfl]
  refine ⟨access (by decide), ?_⟩
  by_cases small : size ≤ 28
  · have plain : codeCount size = size := ite_eq_left small
    have at' : codeAt size size = codeObject + word size := by
      rw [codeAt, codeData, ite_eq_left small]
    rw [plain, ite_eq_right (by simp; omega)]
    rv_window mapped ex
    rw [top, obj, iter, word_low (by omega)]
    exact ⟨access (by decide), _, .refl, rfl, ⟨rfl, top, rfl, at'.symm, op, rfl⟩,
      ⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩, rfl, rfl, rfl⟩
  have plain : codeCount size = size + 29 := ite_eq_right small
  have at' : codeAt size size = codeBuffer + word size := by
    rw [codeAt, codeData, ite_eq_right small]
  rw [plain, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [obj, ptr (by omega), unbias (by omega)]
  refine ⟨access (by decide), ?_⟩
  rv_window mapped ex
  rw [top, iter]
  exact ⟨access (by decide), _, .refl, rfl, ⟨rfl, top, rfl, at'.symm, op, rfl⟩,
    ⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩, rfl, rfl, rfl⟩

/-- The result object survives writes that miss its fields and its buffer. -/
theorem Kept.after {heap : Memory} (h : Kept kept m)
    (object : ∀ (a : Word) k, 29912 ≤ a.toNat → a.toNat + k ≤ 29944 →
      readLE heap a k = readLE m a k)
    (buffer : ∀ (a : Word) k, 0x4800000 ≤ a.toNat → a.toNat + k ≤ 0x4800000 + 15000 →
      readLE heap a k = readLE m a k) : Kept kept heap := by
  have limit : kept.length ≤ 15000 := by
    by_cases small : kept.length ≤ 28
    · omega
    obtain ⟨_, _, _, _, _⟩ := h.external (by omega)
    omega
  have base := resultData_toNat kept.length
  refine ⟨(object _ _ (by decide) (by decide)).trans h.count, fun large => ?_, ?_⟩
  · obtain ⟨ptr, cap, covers, small, room⟩ := h.external large
    exact ⟨(object _ _ (by decide) (by decide)).trans ptr, cap, covers, small,
      (object _ _ (by decide) (by decide)).trans room⟩
  apply h.bytes.after
  intro i hi
  apply KeyHash.byte_of_read
  have place : (resultData kept.length + word i).toNat = (resultData kept.length).toNat + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at base <;> omega
  by_cases small : kept.length ≤ 28
  · rw [ite_eq_left small] at base
    exact object _ _ (by omega) (by omega)
  rw [ite_eq_right small] at base
  exact buffer _ _ (by omega) (by omega)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan after the reader has returned its outcome. -/
structure ReadBack (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (cursor removed : Nat) (s : State) : Prop where
  /-- Control is at the test of the reader's result. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 308
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The registers still hold the cursor before the opcode. -/
  regs : Regs r s.regs code.length cursor kept.length removed
  /-- The lengths of the remaining bytes are available for the final append. -/
  rest : s.regs 9 = word (code.length - cursor) ∧ s.regs 18 = word (code.length - cursor)
  /-- The spilled addresses are intact. -/
  spilled : readLE s.mem (deleteFrame + 0) 8 = deleteFrame + 64 ∧
    readLE s.mem (deleteFrame + 8) 8 = resultObject
  /-- The result object holds the bytes kept so far. -/
  result : Kept kept s.mem
  /-- The reader's result agrees with the parser on the unread suffix. -/
  outcome : Core.ReadResult (code.drop cursor) (codeAt code.length cursor)
    (readLE s.mem (deleteFrame + 64) 8) (readLE s.mem (deleteFrame + 60) 4) (s.regs 10)
  /-- The cursor before the opcode is inside the script code. -/
  bound : cursor ≤ code.length
  /-- Every deletion moved the cursor. -/
  few : removed ≤ cursor

/-- The linked reader returns to the scan with the next opcode or a failure. -/
theorem Probe.read
    (h : Probe (coreRV64FindAndDeleteBase + 282) script code pattern kept data r cursor
      removed s) :
    ∃ t, CheckedTrace permissions s t ∧ Reads s.mem t.mem ∧
      ReadBack script code pattern kept data r cursor removed t := by
  have ex := executable .findAndDelete (by decide +kernel)
  have size := h.inputs.code.bound
  obtain ⟨u, path, pc, call, regs, nine, wide, mem⟩ := askReader h.inputs.mapped ex h.regs.1
      h.locals.1
    h.inputs.code.count h.inputs.code.pointer size
  rw [← h.pc] at path
  have inputs : Inputs script code pattern data u.mem := mem ▸ h.inputs
  have locals : Locals u.mem code.length cursor := mem ▸ h.locals
  have width : (code.drop cursor).length = code.length - cursor := List.length_drop
  have inside := h.bound
  have here := codeAt_toNat size h.bound
  have base := codeData_toNat code.length
  have cell : GetOp.guardAddress coreRV64GetOpBase u.mem = 0x6028 :=
    inputs.image.field (base := 0xd04a98) inputs.size rfl (by decide)
  have suffix : Core.ScriptRange u.mem (codeAt code.length cursor)
      (codeAt code.length code.length) (code.drop cursor) := inputs.code.bytes.drop h.bound
  have low {b : Word} {k : Nat} (fit : b.toNat + k ≤ 29840 + 72) (high : 29728 ≤ b.toNat) :
      DisjointRead b k (codeAt code.length cursor) (code.drop cursor).length := by
    apply away
    split at base <;> omega
  have entry : (GetOp.area u.regs).Entry 112 coreRV64GetOpBase coreRV64GetOp u.mem
      (codeAt code.length cursor) (u.regs 11) (code.drop cursor) := by
    rw [call.area, call.2.2.2.1]
    obtain ⟨it, dst, sep, _⟩ := readArea_fields
    exact ⟨it, dst, sep, ⟨away (by decide +kernel), away (by decide +kernel),
      away (by decide +kernel)⟩, inputs.image.mapped inputs.size (imageIndex coreRV64GetOpBase)
      rfl (by decide +kernel), ⟨low (by decide) (by decide), low (by decide) (by decide),
      low (by decide) (by decide)⟩, suffix, locals.2.2⟩
  have legible : Span permissions.readable (codeAt code.length cursor)
      (code.drop cursor).length := by
    by_cases small : code.length ≤ 28
    · rw [ite_eq_left small] at base
      exact readable (by omega)
    rw [ite_eq_right small] at base
    exact (KeyHash.poolSpan (by omega)).mono fun _ x => x.1
  have reach : GetOp.ReaderAccess permissions coreRV64GetOpBase u.regs u.mem
      (codeAt code.length cursor) (code.drop cursor).length := by
    have area := call.area
    exact ⟨executable .reader (by decide +kernel), access (by decide),
      by rw [cell]; exact access (by decide),
      by rw [area]; exact readable (by decide),
      by rw [area]; exact writable (by decide) (by decide),
      by rw [area]; decide, legible,
      by rw [call.2.2.1]; exact access (by decide),
      by rw [call.2.2.1]; exact writableAt (by decide),
      by rw [call.2.2.2.2.1]; exact writableAt (by decide)⟩
  have got : DisjointRead (GetOp.area u.regs).sp 112 (coreRV64GetOpBase + 0x6b153e) 8 := by
    rw [call.area]
    exact away (by decide)
  have guard : (GetOp.area u.regs).Clear 112 (GetOp.guardAddress coreRV64GetOpBase u.mem) 8 := by
    rw [call.area, cell]
    exact ⟨away (by decide), away (by decide), away (by decide)⟩
  obtain ⟨_, t, steps, _, jump, dest, abi, frame, res⟩ :=
    GetOp.checked_getScriptOp entry got guard reach (by rw [call.1]; decide) call.2.2.2.2.2
  have run := steps.tail jump
  rw [← pc] at run
  rw [call.area] at frame
  rw [call.2.2.1, call.2.2.2.2.1] at res
  have small : Framed u.mem t.mem deleteScratch 184 :=
    fun _ _ gap => frame _ _ ⟨gap.storeField 0 112 (by decide),
      gap.storeField 176 8 (by decide), gap.storeField 172 4 (by decide)⟩
  have reads : Reads u.mem t.mem := .frame (readerFrame frame)
  have saved : DeleteSaved r u.mem := mem ▸ h.saved
  have saved₁ : DeleteSaved r t.mem := by
    have small' := small
    unfold Framed at small'
    simpa (disch := exact away (by decide)) only [DeleteSaved, small'] using saved
  have result : Kept kept u.mem := mem ▸ h.result
  have object : Kept kept t.mem := result.after (fun a k lo hi => small a k (away (by
      rw [show deleteScratch.toNat = 29728 from rfl]; omega))) (fun a k lo hi => small a k (away (by
      rw [show deleteScratch.toNat = 29728 from rfl]; omega)))
  have slots := h.regs.2
  refine ⟨t, path.trans run, mem ▸ reads, dest.trans call.1, inputs.after reads, saved₁, ?_,
    ?_, ⟨?_, ?_⟩, object, res, h.bound, h.few⟩
  · obtain ⟨_, top, gp, tp, a, b, c, d, e, f, g, i, j, k, l, n⟩ := abi
    simpa only [Regs, Cursors, DeleteLive, top, gp, tp, a, b, c, d, e, f, g, i, j, k, l, n]
      using regs
  · obtain ⟨_, _, _, _, _, b, c, _⟩ := abi
    exact ⟨b.trans (nine.trans slots.1), c.trans (wide.trans slots.2.1)⟩
  · exact (frame _ _ ⟨away (by decide), away (by decide), away (by decide)⟩).trans locals.1
  exact (frame _ _ ⟨away (by decide), away (by decide), away (by decide)⟩).trans locals.2.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
