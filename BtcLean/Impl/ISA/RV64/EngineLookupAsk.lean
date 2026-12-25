import BtcLean.Impl.ISA.RV64.EngineLookupInput
import BtcLean.Impl.ISA.RV64.EngineProgram
import BtcLean.Impl.ISA.RV64.FetchPrevOutAsk

/-!
  # The RV64 output lookup up to the allocation of its table

  Checked claims:
  * Writes in the frame of the lookup keep all constructor data.
  * With a fetcher the lookup reaches the allocator and asks for one pointer for
    each input.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.FetchPrevOut (TableCall Spilled)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory} {r args : Nat → Word}
  {sp vm pair script len cap a v n rows row method : Word} {k : Nat}

/-- A word that the constructor reads keeps its value. -/
theorem Seen.now (h : Seen p live sp m a v) (data : FrameData p live sp vm pair m r script len cap
    model heap) : readLE heap a 8 = v := (data.kept _ _ h.2.1 h.2.2.1).trans h.2.2.2

/-- The frame of the lookup misses a word that the constructor reads. -/
theorem Seen.lookup (h : Seen p live sp m a v) (free : StackClear live sp) :
    DisjointRead (lookup sp) 168 a 8 := lookup_apart (free _ _ h.2.1 h.2.2.1)

/-- Writes in the frame of the lookup keep the constructor data. -/
theorem FrameData.inLookup (data : FrameData p live sp vm pair m r script len cap model heap)
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (frame : Framed heap out (lookup sp) 168)
    (outer : readLE out (lookup sp + 128) 8 = readLE heap (lookup sp + 128) 8) :
    FrameData p live sp vm pair m r script len cap model out := by
  have top : lookup sp + 128 = sp := by
    unfold lookup
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [top] at outer
  refine data.quiet free engine array (fun a n away => frame a n (lookup_apart away))
    (fun off n lo hi => frame _ _ fun i bound => ?_) outer
  have addr : sp + off + BitVec.ofNat 64 i - lookup sp = 128 + (off + BitVec.ofNat 64 i) := by
    unfold lookup
    generalize BitVec.ofNat 64 i = x
    bv_decide
  rw [addr, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 168 ≤ (128 + (off.toNat + i % 2^64) % 2^64) % 2^64
  omega

private theorem jumps
    (code : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline m)
    (ex : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ (∀ i, i ≠ 5 → i ≠ 31 → t.regs i = r i) ∧ t.mem = m) := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ _ => by simp [put, *], rfl⟩

/-- The lookup asks the allocator for its table. -/
theorem LookupInput.asks (h : LookupInput p live sp m r n rows row method)
    (data : FrameData p live sp vm pair m r script len cap model heap)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (src : Transaction p live sp (r 13))
    (free : StackClear live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (write : Span p.writable (lookup sp) 168)
    (guard : DataAccess p.readable (r 27 + 16) 8) (stable : Span live (r 27 + 16) 8)
    (apart : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (a2 : args 2 = sp) (a27 : args 27 = r 27) (a10 : args 10 = r 13) (a11 : args 11 = r 14)
    (a12 : args 12 = r 9) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase, args, heap⟩ (fun t =>
      TableCall p (lookup sp) (r 27) n t ∧ Spilled heap args (lookup sp) n t.mem ∧
        FrameData p live sp vm pair m r script len cap model t.mem) := by
  have code := fetch.after data.kept
  have top : sp = lookup sp + 128 := by
    unfold lookup
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have low : (lookup sp).toNat % 8 = 0 := by
    have := env.aligned
    unfold lookup
    rw [BitVec.toNat_add, show (-128 : Word).toNat = 2 ^ 64 - 128 from by decide]
    omega
  have field : Span live (r 13 + 16) 8 ∧ DisjointRead sp 296 (r 13 + 16) 8 :=
    ⟨by simpa using src.2.2.1.field 16 8 (by decide),
      by simpa using src.2.2.2.field 16 8 (by decide)⟩
  have few := h.few
  have inside := h.inside
  have big : (n.toInt : Int) = n.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have small : ((r 14).toInt : Int) = (r 14).toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  obtain ⟨⟨pc, r1, m1⟩, path, pc1, link, sp1, g1, type, len1, cap1, spill⟩ :=
    FetchPrevOut.asks (r := args) (n := n) code.1 code.2.1
      (lookup_apart (free _ _ code.2.2.1 code.2.2.2)) write low (a2.trans top)
      (by rw [a27]; exact guard)
      (by rw [a27, a2, data.kept _ _ stable apart]; exact room) (by rw [a12]; exact h.some)
      (by rw [a10]; exact Spend.rvSlot src.1 src.2.1 (by decide) (by decide) (by decide))
      (by rw [a10]; exact lookup_apart (free _ _ field.1 field.2))
      (by rw [a10, data.kept _ _ field.1 field.2]; exact h.count)
      (by rw [a11]; omega) (by rw [a11]; omega)
  dsimp only at pc1 link sp1 g1 type len1 cap1 spill
  subst pc1
  have now := data.inLookup free engine array spill.frame spill.outer
  have ready := support.after now.kept
  have type' := h.type.after now.kept
  obtain ⟨⟨pc, r2, m2⟩, jump, pc2, regs, mem⟩ :=
    jumps (r := r1) ready.jump.1 ready.jump.2.1
  dsimp only at pc2 regs mem
  subst pc2 mem
  exact ⟨_, path.trans jump, {
    pc := rfl
    link := (regs 1 (by decide) (by decide)).trans link
    stack := (regs 2 (by decide) (by decide)).trans sp1
    thread := (regs 27 (by decide) (by decide)).trans (g1.trans a27)
    type := (regs 10 (by decide) (by decide)).trans type
    size := ⟨(regs 11 (by decide) (by decide)).trans len1,
      (regs 12 (by decide) (by decide)).trans cap1⟩
    code := ⟨ready.allocator.1, ready.allocator.2.1⟩
    entry := ⟨type'.1, type'.2.1⟩ }, spill, now⟩

end BtcLean.Impl.ISA.RV64.NewEngine
