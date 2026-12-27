import BtcLean.Impl.ISA.Core.PushOnlyStep
import BtcLean.Impl.ISA.RV64.Chain.ReadParse
import BtcLean.Impl.ISA.RV64.Chain.SigOps
import BtcLean.Impl.ISA.RV64.GetOpNull

/-!
# Core's script reader without a place for the data on RV64

Some callers of `GetScriptOp` need only the opcodes. They pass a null pointer
in place of the vector.

Checked claims:

* `leads_readNull`: the reader returns the next token of the script, moves the
  cursor behind it, and changes nothing else outside its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8} {cell ptr : Word}

private theorem same_reader : coreRV64GetScriptOp = TokenizerImages.coreRV64GetOp := by
  delta coreRV64GetScriptOp TokenizerImages.coreRV64GetOp
  exact Eq.refl _

/-- `GetScriptOp` without a place for the data. -/
theorem leads_readNull (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 112#64, 112))
    (cursor : Owned p.readable p.writable 8 (r 10, 8))
    (opcode : Owned p.readable p.writable 4 (r 12, 4)) (text : BytesAt p ptr bytes m)
    (small : bytes.length < 2 ^ 31) (one : Apart (r 2 - 112#64, 112) (r 10, 8))
    (two : Apart (r 2 - 112#64, 112) (r 12, 4)) (three : Apart (r 10, 8) (r 12, 4))
    (at_ : readLE m (r 10) 8 = ptr) (stop : r 11 = ptr + BitVec.ofNat 64 bytes.length)
    (null : r 13 = 0#64) :
    Leads p lib ⟨coreRV64GetScriptOpBase, r, m⟩ (Returned ⟨coreRV64GetScriptOpBase, r, m⟩
      [(r 10, 8), (r 12, 4), (r 2 - 112#64, 112)] fun q heap => Core.ReadResult bytes ptr
        (readLE heap (r 10) 8) (readLE heap (r 12) 4) (q 10)) := by
  have low : r 2 + (-112) = r 2 - 112#64 := by bv_decide
  have clear {a : Word} {n : Nat} (fix : Fixed p.writable (a, n)) :
      (GetOp.area r).Clear 112 a n := by
    unfold GetOp.area Core.Area.Clear
    rw [low]
    exact ⟨(apart_fixed fix stack.write .refl .refl).reads,
      (apart_fixed fix cursor.write .refl .refl).reads,
      (apart_fixed fix opcode.write .refl .refl).reads⟩
  obtain ⟨mapped, access⟩ := code .getScriptOp
  simp only [CoreBlockRV64.image, same_reader] at mapped access
  have view : Core.ScriptRange m ptr (r 11) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [stop, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have slot : coreRV64GetScriptOpBase + 0x6b153e#64 = guardSlot := by decide
  have guardAt : GetOp.guardAddress coreRV64GetScriptOpBase m = cell := by
    unfold GetOp.guardAddress
    exact slot ▸ host.slotValue
  have entry : (GetOp.area r).Entry 112 coreRV64GetScriptOpBase TokenizerImages.coreRV64GetOp m ptr
      (r 11) bytes := by
    refine ⟨?_, ?_, three.reads, clear (fixed_text access), mapped, clear text.given.fixed, view,
      at_⟩
    · unfold GetOp.area
      rw [low]
      exact one.reads
    · unfold GetOp.area
      rw [low]
      exact two.reads
  have run := GetOp.checked_getScriptOp entry (by
      refine (?_ : (GetOp.area r).Clear 112 _ _).1
      exact slot ▸ clear host.slotFixed) (by rw [guardAt]; exact clear host.guardFixed)
    ⟨access, ⟨by rw [slot]; exact host.slot.aligned, by rw [slot]; exact host.slot.read⟩, by
      rw [guardAt]; exact ⟨host.guard.aligned, host.guard.read⟩, by
      unfold GetOp.area; rw [low]; exact stack.read, by
      unfold GetOp.area; rw [low]; exact stack.write, by
      unfold GetOp.area; rw [low]; exact stack.aligned, text.given.shown.read, by region, by region,
      by region⟩ (even_target _ link) null
  refine (leads_returns run).mono fun t done => ?_
  obtain ⟨pc, ⟨_, h2, h3, h4, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, keep,
    result⟩ := done
  refine ⟨⟨pc, h2, fun j mem => ?_⟩, ?_, result⟩
  · simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> assumption
  · intro x gap
    have one (q) (mem : q ∈ [(r 10, 8), (r 12, 4), (r 2 - 112#64, 112)]) :
        DisjointRead q.1 q.2 x 1 := by
      intro i lt
      obtain rfl : i = 0 := by omega
      simpa using gap q mem
    have eq := keep x 1 ⟨by unfold GetOp.area; rw [low]; exact one (r 2 - 112#64, 112) (by simp),
      one (r 10, 8) (by simp), one (r 12, 4) (by simp)⟩
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Chain
