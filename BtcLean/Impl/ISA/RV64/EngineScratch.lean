import BtcLean.Impl.ISA.RV64.EngineWitnessFrame

/-!
# The data that btcd's NewEngine keeps over a call on RV64

btcd's `NewEngine` calls `buildWitnessProgram`, which calls other functions. All of them
write to one area of the stack below the frame of `NewEngine`.

Checked claims:

* `saved_apart`: an area that ends at most 72 bytes above the stack pointer misses the
  saved words of `NewEngine`.
* `FrameData.afterScratch`: a call that writes only to such an area keeps the engine, the
  two script headers, the saved words and the live bytes.
* `FrameData.afterKept`: the same for a call that also reaches the runtime.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {sp vm pair script len cap b : Word} {k : Nat}

/-- An area of `k` bytes at `b` that a function called by `NewEngine` may write. -/
structure Scratch (live : Word → Prop) (sp vm pair b : Word) (k : Nat) : Prop where
  /-- The live bytes outside the frame of `NewEngine` lie outside the area. -/
  free : ∀ a n, Span live a n → DisjointRead sp 296 a n → DisjointRead b k a n
  /-- So does the engine. -/
  engine : DisjointRead b k vm 440
  /-- So does the pair of script headers. -/
  array : DisjointRead b k pair 48
  /-- So do the saved words of `NewEngine`. -/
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

/-- `NewEngine` still has its data if the reads of the engine, of the script headers, of
its saved words and of the live bytes give the same values. -/
private theorem FrameData.keeps (data : FrameData p live sp vm pair m r script len cap model heap)
    (engine : ∀ off n : Nat, off + n ≤ 440 →
      readLE out (vm + BitVec.ofNat 64 off) n = readLE heap (vm + BitVec.ofNat 64 off) n)
    (array : ∀ off n : Nat, off + n ≤ 48 →
      readLE out (pair + BitVec.ofNat 64 off) n = readLE heap (pair + BitVec.ofNat 64 off) n)
    (slots : ∀ (off : Word) (n : Nat), 72 ≤ off.toNat → off.toNat + n ≤ 296 →
      readLE out (sp + off) n = readLE heap (sp + off) n)
    (link : readLE out sp 8 = readLE heap sp 8)
    (kept : ∀ a n, Span live a n → DisjointRead sp 296 a n → readLE out a n = readLE heap a n) :
    FrameData p live sp vm pair m r script len cap model out := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 := by
    simpa using array off.toNat 8 fits
  refine ⟨data.engine, data.array, ?_, ?_, ?_, (slots _ _ (by decide) (by decide)).trans
    data.pairSlot, (slots _ _ (by decide) (by decide)).trans data.vmSlot, ?_,
    data.kept.trans kept⟩
  · intro off fits
    have val := engine off.toNat 1 fits
    rw [readByte, readByte] at val
    replace val := congrArg (BitVec.truncate 8) val
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at val
    have eq : out (vm + off) = heap (vm + off) := by simpa using val
    exact eq.trans (data.bytes off fits)
  · simp (disch := decide) only [SliceAt, same]
    exact data.unlocking
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.locking
  · have saved := data.saved
    constructor
    · simpa using link.trans (by simpa using saved.link : readLE heap sp 8 = r 1)
    all_goals simp (disch := decide) only [slots]
    exacts [saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk, saved.pkLength,
      saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache, saved.hashCache,
      saved.amount, saved.itab, saved.fetcher]

/-- Each engine byte, script header and saved argument keeps its value. -/
theorem FrameData.afterScratch (data : FrameData p live sp vm pair m r script len cap model heap)
    (area : Scratch live sp vm pair b k) (keep : Framed heap out b k)
    (link : readLE out sp 8 = readLE heap sp 8) :
    FrameData p live sp vm pair m r script len cap model out :=
  data.keeps (fun off n fits => keep _ _ (area.engine.field off n fits))
    (fun off n fits => keep _ _ (area.array.field off n fits))
    (fun off n lo fits => keep _ _ (area.saved off n lo fits)) link
    (fun a n alive away => keep a n (area.free a n alive away))

/-- `NewEngine` keeps its data over a call that writes to the area and that reaches the
runtime, if the runtime keeps the objects and the live bytes. -/
theorem FrameData.afterKept (data : FrameData p live sp vm pair m r script len cap model heap)
    (area : Scratch live sp vm pair b k) (frame : LiveFrame live sp)
    (keep : Preserved (roots live vm pair) b k heap out)
    (link : readLE out sp 8 = readLE heap sp 8) :
    FrameData p live sp vm pair m r script len cap model out :=
  data.keeps (fun off n fits => keep _ _
      ((data.engine.protectedSpan.mono fun _ => .inl).field off n fits)
      (area.engine.field off n fits))
    (fun off n fits => keep _ _ (data.array.protectedSpan.field off n fits)
      (area.array.field off n fits))
    (fun off n lo fits => keep _ _ (by
      have := frame.2.field (off.toNat - 72) n (by omega)
      rw [BitVec.add_assoc, show (72 : Word) + BitVec.ofNat 64 (off.toNat - 72) = off by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        change (72 + _) % 2 ^ 64 = _
        omega] at this
      exact this.mono fun _ h => .inl (.inl h)) (area.saved off n lo fits)) link
    (fun a n alive away => keep a n (alive.mono fun _ h => .inl (.inl h))
      (area.free a n alive away))

end BtcLean.Impl.ISA.RV64.NewEngine
