import BtcLean.Impl.ISA.X86.EngineWitnessAccess

/-!
  # The stack area of a call of btcd's NewEngine on x86-64

  NewEngine calls functions that write below its frame and to the lowest words of
  its frame.

  Checked claims:
  * Such a call keeps the engine, both script headers and the saved words of
    NewEngine.
  * So does a call that reaches the runtime, if the runtime keeps the objects.
  * The frame of the function that looks for a witness program is such an area.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead readByte)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt roots)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {sp vm pair script len cap b : Word} {k : Nat}

/-- An area of `k` bytes at `b` that a function called by NewEngine may write. -/
structure Scratch (live : Word → Prop) (sp vm pair b : Word) (k : Nat) : Prop where
  /-- The live bytes outside the frame of NewEngine lie outside the area. -/
  free : ∀ a n, Span live a n → DisjointRead sp 296 a n → DisjointRead b k a n
  /-- So does the engine. -/
  engine : DisjointRead b k vm 440
  /-- So does the pair of script headers. -/
  array : DisjointRead b k pair 48
  /-- So do the saved words of NewEngine. -/
  saved : ∀ (off : Word) (n : Nat), 72 ≤ off.toNat → off.toNat + n ≤ 296 →
    DisjointRead b k (sp + off) n

/-- An area that ends at most 72 bytes above the stack pointer misses the saved
words. -/
theorem saved_apart {d : Word} (top : b + d = sp) (fits : k ≤ d.toNat + 72)
    (small : d.toNat + 296 < 2 ^ 64) (off : Word) (n : Nat) (lo : 72 ≤ off.toNat)
    (hi : off.toNat + n ≤ 296) : DisjointRead b k (sp + off) n := by
  have wide : DisjointRead (b + 0#64) k (b + (d + off)) n := by
    apply DisjointRead.atOffsets
    intro i
    have := i.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rwa [BitVec.add_zero, ← BitVec.add_assoc, top] at wide

/-- The frame of the function that looks for a witness program. -/
theorem Scratch.native (free : StackClearAt true live sp) (engine : Clear sp vm 440)
    (array : Clear sp pair 48) : Scratch live sp vm pair (frame sp) 161 :=
  ⟨fun a n alive away => (free a n alive away).clear.witness, engine.witness, array.witness,
    saved_apart (d := 96) (BuildWitness.link sp) (by decide) (by decide)⟩

/-- NewEngine still has its data if the reads of the engine, of the script headers, of
its saved words and of the live bytes give the same values. -/
private theorem FrameData.same (data : FrameData p live sp vm pair m r script len cap model heap)
    (engine : ∀ off n : Nat, off + n ≤ 440 →
      readLE out (vm + BitVec.ofNat 64 off) n = readLE heap (vm + BitVec.ofNat 64 off) n)
    (array : ∀ off n : Nat, off + n ≤ 48 →
      readLE out (pair + BitVec.ofNat 64 off) n = readLE heap (pair + BitVec.ofNat 64 off) n)
    (preserve : ∀ (off : Word) (n : Nat), 72 ≤ off.toNat → off.toNat + n ≤ 296 →
      readLE out (sp + off) n = readLE heap (sp + off) n)
    (kept : ∀ a n, Span live a n → DisjointRead sp 296 a n → readLE out a n = readLE heap a n) :
    FrameData p live sp vm pair m r script len cap model out := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 := by
    simpa using array off.toNat 8 fits
  refine ⟨data.engine, data.array, ?_, ?_, ?_, (preserve _ _ (by decide) (by decide)).trans
    data.pairSlot, (preserve _ _ (by decide) (by decide)).trans data.vmSlot,
    data.saved.transfer preserve, data.kept.trans kept⟩
  · intro off fits
    have val := engine off.toNat 1 fits
    rw [readByte, readByte] at val
    replace val := congrArg (BitVec.truncate 8) val
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at val
    have eq : out (vm + off) = heap (vm + off) := by simpa using val
    exact eq.trans (data.bytes off fits)
  · unfold SliceAt
    rw [same _ (by decide), same _ (by decide), same _ (by decide)]
    exact data.unlocking
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
  simpa only [SliceAt, BitVec.add_assoc] using data.locking

/-- Each engine byte, script header and saved argument keeps its value. -/
theorem FrameData.afterScratch (data : FrameData p live sp vm pair m r script len cap model heap)
    (area : Scratch live sp vm pair b k) (keep : Framed heap out b k) :
    FrameData p live sp vm pair m r script len cap model out :=
  data.same (fun off n fits => keep _ _ (area.engine.field off n fits))
    (fun off n fits => keep _ _ (area.array.field off n fits))
    (fun off n lo fits => keep _ _ (area.saved off n lo fits))
    (fun a n alive away => keep a n (area.free a n alive away))

/-- The same holds if a call to the runtime changes other bytes too, but keeps the
objects and the live bytes. -/
theorem FrameData.afterKept (data : FrameData p live sp vm pair m r script len cap model heap)
    (area : Scratch live sp vm pair b k) (frame : LiveFrame live sp)
    (keep : Preserved (roots live vm pair) b k heap out) :
    FrameData p live sp vm pair m r script len cap model out :=
  data.same (fun off n fits => keep _ _
      ((data.engine.protectedSpan.mono fun _ => .inl).field off n fits)
      (area.engine.field off n fits))
    (fun off n fits => keep _ _ (data.array.protectedSpan.field off n fits)
      (area.array.field off n fits))
    (fun off n lo fits => keep _ _ (by
      have := frame.field (off.toNat - 72) n (by omega)
      rw [BitVec.add_assoc, show (72 : Word) + BitVec.ofNat 64 (off.toNat - 72) = off by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        change (72 + _) % 2 ^ 64 = _
        omega] at this
      exact this.mono fun _ h => .inl (.inl h)) (area.saved off n lo fits))
    (fun a n alive away => keep a n (alive.mono fun _ h => .inl (.inl h))
      (area.free a n alive away))

end BtcLean.Impl.ISA.X86.NewEngine
