import BtcLean.Impl.ISA.X86.EngineScratch

/-!
  # A call of btcd's NewEngine that reaches the runtime on x86-64

  NewEngine calls a function that calls the runtime. The runtime may change any byte
  that is not protected. So this call changes more than its stack area.

  Checked claims:
  * If the runtime keeps the two objects and the live bytes, then such a call keeps the
    engine, both script headers and the saved words of NewEngine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead readByte)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt roots)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {sp vm pair script len cap b : Word} {k : Nat}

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

/-- NewEngine keeps its data over a call that writes to the area and that reaches the
runtime, if the runtime keeps the objects and the live bytes. -/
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
