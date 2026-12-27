import BtcLean.Impl.ISA.RV64.OpCheckSigServed
import BtcLean.Impl.ISA.RV64.ScriptHashAdvance
import BtcLean.Impl.ISA.RV64.ScriptHashLock
import BtcLean.Impl.ISA.StackSparedRead

/-!
  # What OP_CHECKSIG leaves behind in the opcode loop on RV64

  Checked claims:
  * After a verdict, only free memory, the area of the opcode, the length and
    one slot of the main stack differ.
  * The new top item is the verdict, in a new object if it is true.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.OpCheckSig (Pushed)
open BtcLean.Impl.ISA.RV64.SavedStack

variable {p : Permissions} {H : GoHeap} {a : StackArea} {c : OpCheckSig.Call} {I : Word → Prop}
  {m : Memory} {main g : Word} {d spent : Nat} {bit : Bool} {t : State}

private theorem spared {o x : Word} {k : Nat} (far : k ≤ (x - o).toNat) (v : Word)
    (m : Memory) : storeLE k m o v x = m x := by
  rw [storeLE, ite_eq_right (by omega)]

/-- A verdict on the stack, seen from the loop. -/
theorem _root_.BtcLean.Impl.ISA.RV64.OpCheckSig.Pushed.seen
    (pushed : Pushed p H a c main d bit spent m t)
    (engine : GoOwned p H a I c.vm 440 m) (items : GoOwned p H a I main (24 * 1003) m)
    (apart : DisjointRead main (24 * 1003) c.vm 440) (lt : d < 1003)
    (header : NewEngine.SliceAt m (c.vm + 288) main (word d) 1003) :
    (∀ x, H.Safe a.sp m x → a.Off x → 8 ≤ (x - (c.vm + 296)).toNat →
      24 ≤ (x - StackPush.slot main d).toNat → t.mem x = m x) ∧
    H.Grown spent m t.mem ∧
    NewEngine.SliceAt t.mem (c.vm + 288) main (word (d + 1)) 1003 ∧
    ∃ ptr, NewEngine.SliceAt t.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) ∧
      (bit = true → Span p.readable ptr 1 ∧ t.mem ptr = 1 ∧ ¬H.live m ptr ∧ H.live t.mem ptr) := by
  obtain ⟨heap, ptr, step, eq, verdict⟩ := pushed.pushed
  have fits : 24 * d + 24 ≤ 24 * 1003 := by omega
  have slotGap : DisjointRead (StackPush.slot main d) 24 c.vm 440 :=
    apart.storeField (24 * d) 24 fits
  have far (x : Word) (one : 8 ≤ (x - (c.vm + 296)).toNat)
      (two : 24 ≤ (x - StackPush.slot main d).toNat) : t.mem x = heap x := by
    rw [eq]
    have h := (StackPush.framed heap c.vm main d ptr (word bit.toNat) (word bit.toNat))
    refine (byte_of_read (h x 1 (at_byte two))).trans (spared one _ _)
  have grown : H.Grown spent m t.mem := step.grown.then fun x mine =>
    far x (length_apart (at_byte (engine.records mine)))
    (slot_apart lt (at_byte (items.records mine)))
  have header1 : NewEngine.SliceAt heap (c.vm + 288) main (word d) 1003 := by
    have field (off : Nat) (k : Nat) (fits : off + k ≤ 440) :
        readLE heap (c.vm + word off) k = readLE m (c.vm + word off) k :=
      step.reads (Span.field ⟨engine.off.1, fun i hi => ⟨engine.off.2 i hi, engine.safe.2 i hi⟩⟩
        off k fits)
    have h0 := field 288 8 (by decide)
    have h1 := field 296 8 (by decide)
    have h2 := field 304 8 (by decide)
    simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at header ⊢
    exact ⟨h0.trans header.1, h1.trans header.2.1, h2.trans header.2.2⟩
  have new := StackPush.fields (slots := 1003) header1 slotGap ptr (word bit.toNat)
    (word bit.toNat)
  rw [← eq] at new
  refine ⟨fun x safe off one two => (far x one two).trans (step.kept x safe off), grown, new.1,
    ptr, new.2, fun yes => ?_⟩
  rw [yes] at verdict
  obtain ⟨read, one, fresh, live⟩ := verdict
  have free : ∀ i, i < 1 → ¬H.live m (ptr + word i) := fun i hi => by
    obtain rfl : i = 0 := by omega
    rwa [show ptr + word 0 = ptr from BitVec.add_zero _]
  refine ⟨read, (far ptr (length_apart (engine.miss free).flip)
      (slot_apart lt (items.miss free).flip)).trans one,
    fresh, ?_⟩
  have used : H.live t.mem ptr := by
    refine (GoHeap.Grown.plain (H := H) (m := heap) (heap := t.mem) fun x mine => ?_).live ptr live
    exact far x (length_apart (at_byte (engine.records mine)))
      (slot_apart lt (at_byte (items.records mine)))
  exact used

end BtcLean.Impl.ISA.RV64.ScriptHash
