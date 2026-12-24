import BtcLean.Impl.ISA.RV64.RemovalAnswer

/-!
  # The saved words of RV64 removeSignature

  The routine saves its link and the script slice before its first call.

  Checked claims:
  * The prologue establishes the saved words.
  * They survive every step that spares them, and both callees spare them.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {code sig : List UInt8}
  {m heap : Memory} {x sp src len cap back : Word} {r : Nat → Word} {s t : State} {cost : Nat}

/-- The saved words of the frame. -/
structure Slots (c : Call) (size : Nat) (m : Memory) : Prop where
  /-- The return link. -/
  link : readLE m c.sp 8 = c.back
  /-- The script pointer. -/
  src : readLE m (c.sp + 64) 8 = c.src
  /-- The script length. -/
  len : readLE m (c.sp + 72) 8 = word size
  /-- The script capacity. -/
  cap : readLE m (c.sp + 80) 8 = word c.cap

/-- No callee writes a saved word. -/
def Call.Quiet (c : Call) (m heap : Memory) : Prop :=
  ∀ i < 96, i < 8 ∨ 48 ≤ i → heap (c.sp + word i) = m (c.sp + word i)

/-- The saved words survive a quiet step. -/
theorem Slots.after {size : Nat} (h : Slots c size m) (same : c.Quiet m heap) :
    Slots c size heap := by
  have field (off : Nat) (fits : off + 8 ≤ 96) (saved : off + 8 ≤ 8 ∨ 48 ≤ off) :
      readLE heap (c.sp + word off) 8 = readLE m (c.sp + word off) 8 := by
    refine Spend.read_same (a := c.sp + word off) (size := 8) (off := 0) ?_ (by decide)
      |> fun h => by simpa [word] using h
    intro b hb
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact same (off + b) (by omega) (by omega)
  refine ⟨?_, (field 64 (by decide) (by decide)).trans h.src,
    (field 72 (by decide) (by decide)).trans h.len, (field 80 (by decide) (by decide)).trans h.cap⟩
  simpa [word] using (field 0 (by decide) (by decide)).trans (by simpa [word] using h.link)

/-- The prologue establishes the saved words. -/
theorem Entry.slots (entry : Entry c code sig s) :
    Slots c code.length (removeSaved s.mem c.sp s.regs) := by
  have first : readLE (removeSaved s.mem c.sp s.regs) (c.sp + 0) 8 = c.back := by
    unfold removeSaved
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.back
  rw [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at first
  refine ⟨first, ?_, ?_, ?_⟩ <;> unfold removeSaved
  · exact (Scan.read_eight _ _ _).trans entry.slice.1
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.slice.2.1
  repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact (Scan.read_eight _ _ _).trans entry.slice.2.2

/-- What the call takes from the heap at most: a buffer for the push and one
for the script. -/
def callCost (H : GoHeap) (code sig : List UInt8) : Nat :=
  H.charge (pushEncoding sig).length + H.charge code.length

/-- Both callees leave the saved link and the frame from the script slice upwards alone. -/
theorem quiet_byte {i : Nat} (hi : i < 96) (off : i < 8 ∨ 48 ≤ i)
    (deep : 128 ≤ c.sp.toNat) (top : c.sp.toNat + 96 ≤ 2 ^ 64) :
    c.push.Spared (c.sp + word i) ∧ Deletion.Spared (c.find x) (c.sp + word i) := by
  have low := StackArea.below_nat (sp := c.sp) (k := 88) (by omega)
  have lower := StackArea.below_nat (sp := c.sp) (k := 120) (by omega)
  have place : (c.sp + word i).toNat = c.sp.toNat + i := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change 88 ≤ (c.sp + word i - (c.sp - word 88)).toNat
    rw [BitVec.toNat_sub, place, low]
    omega
  · change 16 ≤ (c.sp + word i - (c.sp - word 88 + 96)).toNat
    rw [BitVec.toNat_sub, place, BitVec.toNat_add, low]
    simp only [BitVec.reduceToNat]
    omega
  · change 128 ≤ (c.sp + word i - (c.sp - word 120 - 8)).toNat
    rw [BitVec.toNat_sub, place, BitVec.toNat_sub, lower]
    simp only [BitVec.reduceToNat]
    omega
  change 40 ≤ (c.sp + word i - (c.sp - word 120 + 128)).toNat
  rw [BitVec.toNat_sub, place, BitVec.toNat_add, lower]
  simp only [BitVec.reduceToNat]
  omega

/-- The prologue changes only the stack area, and it spares the slot of the caller's link. -/
theorem saved_step {width : Nat} (frame : Frame p H c code.length width) :
    c.area.Step H 0 m (removeSaved m c.sp r) ∧
      ∀ i < 8, removeSaved m c.sp r (c.sp + word (56 + i)) = m (c.sp + word (56 + i)) := by
  have low (off k : Nat) (fits : off + 8 ≤ k) (b : Word) (mem : (b, k) ∈ [(c.sp, 8),
      (c.sp + 64, 32)]) (m : Memory) (v : Word) :
      Changes [(c.sp, 8), (c.sp + 64, 32)] m (storeLE 8 m (b + BitVec.ofNat 64 off) v) :=
    .store mem fits rfl _ _
  have all := ((((low 0 8 (by decide) c.sp (.head _) m (r 1)).trans
    (low 24 32 (by decide) _ (.tail _ (.head _)) _ (r 13))).trans
    (low 16 32 (by decide) _ (.tail _ (.head _)) _ (r 12))).trans
    (low 8 32 (by decide) _ (.tail _ (.head _)) _ (r 11))).trans
    (low 0 32 (by decide) _ (.tail _ (.head _)) _ (r 10))
  have writes : Changes [(c.sp, 8), (c.sp + 64, 32)] m (removeSaved m c.sp r) := by
    simpa only [removeSaved, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using all
  refine ⟨.stack frame.held fun x off => writes x fun r mem => ?_, fun i hi =>
    writes _ fun r mem => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl
  · exact frame.held.off_base off (by change 8 ≤ 96; decide)
  · exact frame.held.off_high (off := 64) (n := 32) off (by change 64 + 32 ≤ 96; decide)
  all_goals
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega

end BtcLean.Impl.ISA.RV64.Removal
