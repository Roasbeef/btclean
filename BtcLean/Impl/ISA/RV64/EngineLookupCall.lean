import BtcLean.Impl.ISA.RV64.EngineLookupAsk
import BtcLean.Impl.ISA.RV64.FetchPrevOutCall

/-!
  # The RV64 output lookup from its table to the fetcher

  Checked claims:
  * The lookup calls the method of the caller's fetcher with the outpoint of the
    signed input.
  * All constructor data stays.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.FetchPrevOut (FetchCall Asked)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r regs : Nat → Word}
  {sp vm pair script len cap n rows row method : Word}

private theorem bytes {out : Memory} {a : Word} {k j : Nat}
    (kept : Core.Heap.Preserved live sp 296 m out) (alive : Span live a k)
    (apart : DisjointRead sp 296 a k) (lt : j < k) : out (a + word j) = m (a + word j) := by
  have eq := kept _ _ (alive.field j 1 (by omega)) (apart.field j 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word] using congrArg (BitVec.truncate 8) eq

/-- The lookup calls the fetcher with the outpoint of the input. -/
theorem LookupInput.calls (h : LookupInput p live sp m r n rows row method)
    (data : FrameData p live sp vm pair m r script len cap model heap)
    (env : Setup p live sp m) (src : Transaction p live sp (r 13))
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (read : Span p.readable (lookup sp) 168) (write : Span p.writable (lookup sp) 168)
    (b2 : regs 2 = lookup sp) (b27 : regs 27 = r 27)
    (spills : readLE heap (lookup sp + 136) 8 = r 13 ∧ readLE heap (lookup sp + 144) 8 = r 14 ∧
      readLE heap (lookup sp + 152) 8 = r 9 ∧ readLE heap (lookup sp + 160) 8 = r 18) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase + 86, regs, heap⟩ (fun t =>
      FetchCall m (lookup sp) (r 27) method (r 18) row t ∧
        Asked heap (lookup sp) (regs 10) (r 14) row t.mem ∧
        FrameData p live sp vm pair m r script len cap model t.mem) := by
  have code := fetch.after data.kept
  have low : (lookup sp).toNat % 8 = 0 := by
    have := env.aligned
    unfold lookup
    rw [BitVec.toNat_add, show (-128 : Word).toNat = 2 ^ 64 - 128 from by decide]
    omega
  have field (off : Nat) (fits : off + 8 ≤ 64) :
      Span live (r 13 + word off) 8 ∧ DisjointRead sp 296 (r 13 + word off) 8 :=
    ⟨src.2.2.1.field off 8 fits, src.2.2.2.field off 8 fits⟩
  have f8 := field 8 (by decide)
  have f16 := field 16 (by decide)
  have cell {off : Word} (fits : off.toNat + 8 ≤ 64) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (r 13 + off) 8 := Spend.rvSlot src.1 src.2.1 fits (by decide) even
  obtain ⟨⟨pc, r1, m1⟩, path, pc1, link, sp1, g1, self, asked⟩ :=
    FetchPrevOut.calls (r := regs) (n := n) (rows := rows) (row := row) (method := method)
      code.1 code.2.1 (lookup_apart (free _ _ code.2.2.1 code.2.2.2)) read write low b2 rfl spills
      ⟨cell (by decide) (by decide), (data.kept _ _ f16.1 f16.2).trans h.count⟩
      (by simpa [BitVec.ult] using h.inside)
      ⟨cell (by decide) (by decide), lookup_apart (free _ _ f8.1 f8.2),
        (data.kept _ _ f8.1 f8.2).trans h.table⟩
      ⟨h.entry.1, h.entry.lookup free, h.entry.now data⟩
      ⟨h.point.1, h.point.2.1, lookup_apart (free _ _ h.point.2.2.1 h.point.2.2.2)⟩
      ⟨h.slot.1, h.slot.lookup free, h.slot.now data⟩
  exact ⟨_, path, {
    pc := pc1
    link := link
    stack := sp1
    thread := g1.trans b27
    self := self
    point := fun j lt => (asked.point j lt).trans
      (bytes data.kept h.point.2.2.1 h.point.2.2.2 lt) }, asked,
    data.inLookup free engine array asked.frame asked.outer⟩

end BtcLean.Impl.ISA.RV64.NewEngine
