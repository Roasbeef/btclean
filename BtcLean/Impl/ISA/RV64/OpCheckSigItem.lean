import BtcLean.Impl.ISA.RV64.OpCheckSigCallers
import BtcLean.Impl.ISA.RV64.ExecuteTopData
import BtcLean.Impl.ISA.RV64.ExecuteCheckFields

/-!
  # The verdict of the RV64 CHECKSIG opcode is the top item

  Checked claims:
  * The item is the byte 1 for a valid signature and empty otherwise.
  * Its Script Boolean is the verdict.
  * The engine and the callers are ready for the final stack check.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute

/-- The item that the opcode pushes. -/
def verdictItem (bit : Bool) : List UInt8 := if bit then [1] else []

/-- Its Script Boolean is the verdict. -/
theorem verdictItem_bool (bit : Bool) : Script.castToBool (verdictItem bit) = bit := by
  cases bit <;> rfl

variable {p : Permissions} {H : GoHeap} {a : StackArea} {c : Call} {live protect : Word → Prop}
  {old pair main ra data capacity : Word} {m first now : Memory} {d spent cap pos ordinal : Nat}
  {count : Nat} {bit : Bool} {t u : State} {r : Nat → Word} {bytes : List UInt8}

private theorem live_apart {ptr b : Word} {n : Nat} (new : ¬H.live m ptr)
    (used : Span (H.live m) b n) : DisjointRead b n ptr 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  by_contra! inside
  have bad := used.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact new (by simpa using bad)

/-- After Step has taken over the pushed item, the engine can run its final
stack check. The runtime must keep the slot and the byte of the item. -/
theorem Pushed.final (pushed : Pushed p H a c main d bit spent
      (storeLE 8 m (c.vm + 296) (word d)) t) (same : u.mem = t.mem)
    (after : PushAfter live first old c.vm main ra (r 27) data 1 bytes pos cap (d + 1) ordinal
      count u)
    (shared : Shared H a live old c.vm pair main (storeLE 8 m (c.vm + 296) (word d)))
    (fields : CheckFields c.vm pair r first (storeLE 8 m (c.vm + 296) (word d)))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (stack : PushStack p (dispatchBase old) c.vm main d 1003)
    (held : Span protect (readLE u.mem (StackPush.slot main d + 0) 8)
        (readLE u.mem (StackPush.slot main d + 8) 8).toNat ∧
      Span protect (StackPush.slot main d) 24) :
    TopData p live protect first old c.vm main ra 1 d
      (readLE u.mem (StackPush.slot main d + 0) 8) (word bit.toNat) (verdictItem bit) u.mem := by
  have inner : 24 * d + 24 ≤ 24 * 1003 := by have := stack.space; omega
  have wide := (stack.away.flip).storeField (24 * d) 24 inner
  have store (b : Word) (k : Nat) (gap : DisjointRead (c.vm + 296) 8 b k) :
      readLE (storeLE 8 m (c.vm + 296) (word d)) b k = readLE m b k := gap.read_store _ _
  have field (off k : Nat) (fits : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 440) :
      readLE u.mem (c.vm + word off) k =
        readLE (storeLE 8 m (c.vm + 296) (word d)) (c.vm + word off) k := by
    have gap : DisjointRead (c.vm + 296) 8 (c.vm + word off) k :=
      DisjointRead.atOffsets c.vm fun j => by
        have := j.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change 8 ≤ (2 ^ 64 - 296 + _) % _
        omega
    rw [same, store _ _ gap]
    exact pushed.read (shared.engine.field off k (by omega)) gap (wide.field off k (by omega))
  obtain ⟨heap, ptr, step, eq, made⟩ := pushed.pushed
  have slice : NewEngine.SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat)
      (word bit.toNat) := by
    rw [same, eq]
    simp (disch := decide) only [StackPush.write, NewEngine.SliceAt, DisjointRead.read_field,
      Scan.read_eight]
    trivial
  have first_ : readLE u.mem (StackPush.slot main d + 0) 8 = ptr := by simpa using slice.1
  have second : readLE u.mem (StackPush.slot main d + 8) 8 = word bit.toNat := slice.2.1
  have len : (verdictItem bit).length = bit.toNat := by cases bit <;> rfl
  rw [first_, second] at held
  rw [first_]
  refine ⟨after.calls, ⟨after.fields.1, after.fields.2.1,
    (field 82 1 (by decide)).trans fields.unmarked, (field 392 8 (by decide)).trans fields.legacy.1,
    after.fields.2.2.1⟩, ?_, after.header, ?_, after.kept⟩
  · rw [show readLE u.mem (c.vm + 0) 4 = _ from (field 0 4 (by decide)).trans fields.flags]
    exact clean
  cases bit with
  | false =>
    have none (b : Word) (n : Nat) : DisjointRead b n ptr ([] : List UInt8).length :=
      fun i hi => absurd hi (Nat.not_lt_zero i)
    exact ⟨slice, fun j hj => absurd hj (Nat.not_lt_zero j), by decide,
      ⟨by have := ptr.isLt; simp [verdictItem]; omega,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩, none _ _, none _ _, held⟩
  | true =>
    obtain ⟨read, one, new, -⟩ := made
    have low := live_apart new (shared.items.mono fun _ h => h.safe.live)
    have byte : u.mem ptr = 1 := by
      have at_ := StackPush.read (n := 1) (a := ptr)
        ((live_apart new (shared.engine.mono fun _ h => h.safe.live)).storeField 296 8 (by decide))
        (low.storeField (24 * d) 24 inner) heap (main := main) (d := d) ptr
        (word true.toNat) (word true.toNat)
      rw [← eq, ← same, readByte, readByte, one] at at_
      have := congrArg (BitVec.setWidth 8) at_
      simpa using this
    refine ⟨slice, fun j hj => ?_, by decide, read, live_apart new shared.frames,
      live_apart new (shared.engine.mono fun _ h => h.safe.live), held⟩
    obtain rfl : j = 0 := by have : j < 1 := hj; omega
    simpa [word, verdictItem] using byte

end BtcLean.Impl.ISA.RV64.OpCheckSig
