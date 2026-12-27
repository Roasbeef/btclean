import BtcLean.Impl.ISA.RV64.SetStackPlace

/-!
  # setStack for a stack that is not empty on RV64

  setStack removes all old items with DropN and pushes the new ones.

  Checked claims:
  * Every run puts the new headers on the stack.
  * It changes only its argument slots and the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Ground Stage spots)
open BtcLean.Impl.ISA.RV64.ScriptHash (belowFrame)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The state after setStack returns. -/
structure Restocked (G : Ground) (a : StackArea) (q link : Word) (n : Nat) (t : State) :
    Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = G.g
  /-- The changes. -/
  spent : GoSpent G.H a.sp (spots G.vm G.main G.rows (a.sp + word 8) 24) (G.H.charge 24) G.start
    t.mem
  /-- The new depth. -/
  count : readLE t.mem (G.vm + 296) 8 = word n
  /-- The new headers. -/
  placed : Placed G.start t.mem G.main q n

variable {G : Ground} {lib : Library} {a : StackArea} {r : Nat → Word} {q link : Word}
  {n k : Nat}

/-- setStack replaces a stack that is not empty. -/
theorem setStack_some (h : Stage G a G.start) (code : RefillCode G.p lib G.H G.I G.start)
    (deep : 304 ≤ a.depth) (slots : 32 ≤ a.top) (ret : r 1 = link) (even : link &&& ~~~1 = link)
    (stack : r 2 = a.sp) (thread : r 27 = G.g) (arg : r 10 = G.vm + 288) (src : r 11 = q)
    (size : r 12 = word n) (count : readLE G.start (G.vm + 296) 8 = word k) (some_ : 0 < k)
    (old : k ≤ 1000) (few : n ≤ 1000) (source : Span G.I q (24 * n) ∧
      Span G.p.readable q (24 * n) ∧ q.toNat % 8 = 0) :
    CheckedArrives G.p ⟨btcdRV64SetStackBase, r, G.start⟩ (Restocked G a q link n) := by
  have f := h.frame
  have wide := h.wide
  have down : a.sp - word 304 + 304 = a.sp := BitVec.sub_add_cancel _ _
  have low := f.held.deep
  have base : (a.sp - word 304).toNat = a.sp.toNat - 304 := StackArea.below_nat (by omega)
  have write := f.held.low (k := 304) (n := 336) f.held.write deep (by omega)
  have read := f.held.low (k := 304) (n := 336) f.held.read deep (by omega)
  have lined : (a.sp - word 304).toNat % 8 = 0 := by have := f.aligned; omega
  have below {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 336 b k := belowFrame f.held span deep (by omega)
  have below208 {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 208 b k := belowFrame f.held span deep (by omega)
  have off {b : Word} {k : Nat} (span : Span G.I b k) : Span a.Off b k := span.mono f.off
  have at_ : G.vm + 288 + 8 = G.vm + 296 := BitVec.add_assoc _ _ _
  have length {b : Word} {k : Nat} (span : Span G.I b k) :
      DisjointRead (G.vm + 288 + 8) 8 b k := by
    rw [at_]
    exact fun i lt => h.depth.apart _ (span.2 i lt)
  have rows {b : Word} {k : Nat} (span : Span G.I b k) : DisjointRead G.main (24 * n) b k := by
    have h : DisjointRead G.main (24 * G.rows) b k := fun i lt => h.rows.apart _ (span.2 i lt)
    simpa using h.storeField 0 (24 * n) (by omega)
  have recordEven : (G.vm + 288).toNat % 8 = 0 := by
    have := h.lined.1
    rw [BitVec.toNat_add]
    change (G.vm.toNat + 288) % 2 ^ 64 % 8 = 0
    omega
  have record := h.read.field 288 24 (by decide)
  have recordOff := record_off h
  have recordRows : DisjointRead G.main (24 * n) (G.vm + 288) 24 := by
    simpa using (record_apart h).storeField 0 (24 * n) (by omega)
  have lengthWrite : DataAccess G.p.writable (G.vm + 288 + 8) 8 := by
    rw [at_]
    refine ⟨?_, h.depth.write⟩
    have := h.lined.1
    rw [BitVec.toNat_add]
    change (G.vm.toNat + 296) % 2 ^ 64 % 8 = 0
    omega
  have headers : 24 * k ≤ 24 * G.rows := by omega
  have site : Site G.p (a.sp - word 304) (G.vm + 288) G.main (r 27) k := by
    rw [thread]
    exact ⟨code.drop.1, ⟨below208 (off code.drop.2.1), length code.drop.2.1⟩, code.nip.1,
      ⟨below208 (off code.nip.2.1), length code.nip.2.1⟩, front write (by decide),
      front read (by decide), lined, ⟨⟨f.guard.1, f.guard.2.1⟩, below208 (off f.guard.2.2),
        length f.guard.2.2⟩, ⟨record, recordEven, lengthWrite⟩, below208 recordOff,
      ⟨front h.rows.read headers, h.lined.2⟩, below208 (front h.rows.off headers)⟩
  have cap : readLE G.start (G.vm + 288 + 16) 8 = word G.rows := by
    rw [show G.vm + 288 + 16 = G.vm + 304 from BitVec.add_assoc _ _ _]
    exact h.header.2.1
  obtain ⟨t, path, pc, sp, g, new, rest, placed, outer⟩ :=
    setStack_run (w := a.sp - word 304) (k := k) (n := n) (q := G.main) (data := q)
    (cap := word G.rows) code.set.2.2 code.set.1 site code.drop.2.2 code.nip.2.2
    (below (off code.set.2.1)) (below (off code.drop.2.1)) (below (off code.nip.2.1))
    (stack.trans down.symm) arg src size write read (by rw [thread]; exact below (off f.guard.2.2))
    (by
      rw [thread, BitVec.toNat_add, base]
      have := f.bound
      have := a.sp.isLt
      change _ < (a.sp.toNat - 304 + 128) % 2 ^ 64
      omega) (by rw [ret]; exact even) some_ old (by omega)
    (by rw [word, BitVec.toNat_ofNat]; omega)
    ⟨h.header.1, by rw [at_]; exact count, cap⟩ (below recordOff) code.barrier.1
    code.barrier.2.2 source.2.1 source.2.2 (front h.rows.write (by omega))
    ⟨rows code.set.2.1, length code.set.2.1⟩
    ⟨below (off code.barrier.2.1), rows code.barrier.2.1, length code.barrier.2.1⟩ recordRows
    (below (front h.rows.off (by omega))).flip
    ⟨below (off source.1), rows source.1, length source.1⟩
  rw [down] at sp outer
  rw [at_] at new
  refine ⟨t, path, pc.trans ret, sp, g.trans thread, ?_, new, placed⟩
  refine (refilled_spent h deep slots (fun x one two three => rest x 1 one ?_ ?_) outer).weaken
    (Nat.zero_le _)
  · rw [at_]
    exact two
  · simpa using three.storeField 0 (24 * n) (by omega)

end BtcLean.Impl.ISA.RV64.SavedStack
