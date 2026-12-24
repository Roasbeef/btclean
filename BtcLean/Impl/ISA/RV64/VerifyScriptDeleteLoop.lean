import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteRealloc

/-!
  # The state at each append of FindAndDelete

  At the head of the loop some kept bytes lie between two cursors and
  still have to be appended. The checked branch depends on the current
  storage of the result. Library calls during the append write only a
  few spilled words, the result object and the result buffer.

  Checked claims:
  * Those writes preserve the inputs, both cursors and the saved registers.
  * The library's copy of an inline result preserves its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions move)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch DeleteSaved codeCount)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m heap : Memory} {idx n len removed cursor : Nat}
  {script code pattern kept : List UInt8} {data : Word} {s t : State}

/-- The append writes two spilled words, the result object and the buffer. -/
def Inner (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (deleteFrame + 16) 16 a k → DisjointRead resultObject 32 a k →
    DisjointRead resultBuffer 15000 a k → readLE heap a k = readLE m a k

theorem Inner.refl : Inner m m := fun _ _ _ _ _ => rfl

theorem Inner.trans {final : Memory} (h : Inner m heap) (tail : Inner heap final) :
    Inner m final := fun a k x y z => (tail a k x y z).trans (h a k x y z)

theorem Inner.spill (h : Framed m heap (deleteFrame + 16) 16) : Inner m heap :=
  fun a k x _ _ => h a k x

theorem Inner.object {width : Nat} (h : Framed m heap resultObject width) (le : width ≤ 32) :
    Inner m heap :=
  fun a k _ y _ => h a k (by simpa using y.storeField 0 width (by omega))

theorem Inner.buffer {off width : Nat} (h : Framed m heap (resultBuffer + word off) width)
    (le : off + width ≤ 15000) : Inner m heap :=
  fun a k _ _ z => h a k (z.storeField off width le)

/-- All three regions lie inside the two regions of the whole scan. -/
theorem Inner.reads (h : Inner m heap) : Reads m heap := by
  intro a k x y
  refine h a k ?_ ?_ y
  · have := x.storeField 128 16 (by decide)
    rwa [show deleteScratch + BitVec.ofNat 64 128 = deleteFrame + 16 from by decide] at this
  have := x.storeField 184 32 (by decide)
  rwa [show deleteScratch + BitVec.ofNat 64 184 = resultObject from by decide] at this

/-- The two spilled addresses and the cursor stay in place. -/
theorem Locals.inner (h : Locals m len cursor) (same : Inner m heap) : Locals heap len cursor := by
  obtain ⟨one, two, three⟩ := h
  exact ⟨(same _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans one,
    (same _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans two,
    (same _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans three⟩

/-- The saved registers and the guard stay in place. -/
theorem savedInner (h : DeleteSaved r m) (same : Inner m heap) : DeleteSaved r heap := by
  have at' (k : Nat) (low : 104 ≤ k) (high : k + 8 ≤ 224) :
      readLE heap (deleteFrame + word k) 8 = readLE m (deleteFrame + word k) 8 := by
    have place : (deleteFrame + word k).toNat = 29840 + k := by
      rw [BitVec.toNat_add, word_toNat (by omega), show deleteFrame.toNat = 29840 from rfl]
      omega
    exact same _ _ (away (by rw [place, show (deleteFrame + 16).toNat = 29856 from rfl]; omega))
      (away (by rw [place, show resultObject.toNat = 29912 from rfl]; omega))
      (away (by rw [place, show resultBuffer.toNat = 0x4800000 from rfl]; omega))
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, n, o, p⟩ := h
  exact ⟨(at' 104 (by decide) (by decide)).trans a, (at' 168 (by decide) (by decide)).trans b,
    (at' 144 (by decide) (by decide)).trans c, (at' 216 (by decide) (by decide)).trans d,
    (at' 208 (by decide) (by decide)).trans e, (at' 200 (by decide) (by decide)).trans f,
    (at' 192 (by decide) (by decide)).trans g, (at' 184 (by decide) (by decide)).trans i,
    (at' 176 (by decide) (by decide)).trans j, (at' 160 (by decide) (by decide)).trans k,
    (at' 152 (by decide) (by decide)).trans l, (at' 136 (by decide) (by decide)).trans n,
    (at' 128 (by decide) (by decide)).trans o, (at' 120 (by decide) (by decide)).trans p⟩

/-- The move service changes only its destination. -/
theorem move_frame (s : State) :
    Framed s.mem (move s).mem (s.regs 10) (s.regs 12).toNat := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [move, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- The move service copies its source. -/
theorem move_byte (s : State) (i : Nat) (hi : i < (s.regs 12).toNat) :
    (move s).mem (s.regs 10 + word i) = s.mem (s.regs 11 + word i) := by
  have off : s.regs 10 + word i - s.regs 10 = word i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have small : (word i).toNat = i := word_toNat (by omega)
  simp only [move, off, small, ite_eq_left hi]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The head of the loop. Bytes idx to cursor still have to be appended. -/
structure Loop (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (idx cursor removed : Nat) (s : State) : Prop where
  /-- The storage of the result selects the entry of the append. -/
  pc : s.pc = coreRV64FindAndDeleteBase + (if kept.length ≤ 28 then 114 else 316)
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The working registers describe the first pending byte and the result. -/
  regs : Regs r s.regs code.length idx kept.length removed
  /-- The cursor is also in a register. -/
  next : s.regs 27 = codeAt code.length cursor
  /-- The cursor is in memory. -/
  locals : Locals s.mem code.length cursor
  /-- The result object holds the bytes kept so far. -/
  result : Kept kept s.mem

/-- The scan has made room for n bytes after the kept bytes. -/
structure Shifted (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (idx n removed : Nat) (t : State) : Prop where
  /-- The registers name both ends of the pending bytes. -/
  site : AtShift r code.length idx kept.length n removed t
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data t.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r t.mem
  /-- The cursor is in memory. -/
  locals : Locals t.mem code.length (idx + n)
  /-- Adding n to the stored size will give the new tagged size. -/
  count : readLE t.mem (deleteFrame + 100) 4 = word (codeCount (kept.length + n) - n)
  /-- A long result will live in the allocated buffer. -/
  external : 28 < kept.length + n → Allocated t.mem (kept.length + n)
  /-- The kept bytes are already at their final place. -/
  bytes : Core.ScriptRange t.mem (resultData (kept.length + n))
    (resultData (kept.length + n) + word kept.length) kept

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
