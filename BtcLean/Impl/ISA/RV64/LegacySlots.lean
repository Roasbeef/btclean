import BtcLean.Impl.ISA.RV64.LegacyEntry

/-!
  # The saved words of RV64 calcSignatureHash

  The routine saves its arguments and its link in the prologue and loads them
  again between its calls.

  Checked claims:
  * The prologue establishes the saved words.
  * They survive every later step.
  * A write to the frame keeps the facts of the call.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s : State}

/-- The saved words of the frame. -/
structure Slots (c : Call) (method : UInt8) (m : Memory) : Prop where
  /-- The return link. -/
  link : readLE m c.sp 8 = c.back
  /-- The base type of the hash type. -/
  mode : readLE m (c.sp + 52) 4 = method.toBitVec.zeroExtend 64 &&& 31
  /-- The hash type. -/
  kind : readLE m (c.sp + 272) 4 = method.toBitVec.zeroExtend 64
  /-- The transaction. -/
  tx : readLE m (c.sp + 280) 8 = c.tx
  /-- The signed input. -/
  index : readLE m (c.sp + 288) 8 = word c.index

/-- No later step writes a saved word. -/
def Call.Quiet (c : Call) (m heap : Memory) : Prop :=
  ∀ i < 296, i < 8 ∨ 48 ≤ i ∧ i < 56 ∨ 240 ≤ i → heap (c.sp + word i) = m (c.sp + word i)

/-- Two steps in a row. -/
theorem Call.Quiet.trans {out : Memory} (h : c.Quiet m heap) (k : c.Quiet heap out) :
    c.Quiet m out := fun i hi off => (k i hi off).trans (h i hi off)

/-- A step that changes only the inner part of the frame. -/
theorem Call.quiet_inner (h : Changes [(c.sp + 56, 184)] m heap) : c.Quiet m heap := by
  intro i hi off
  refine h _ fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have bound := c.sp.isLt
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

/-- The saved words survive a quiet step. -/
theorem Slots.after (h : Slots c method m) (same : c.Quiet m heap) : Slots c method heap := by
  have field (off n : Nat) (fits : off + n ≤ 296)
      (saved : off + n ≤ 8 ∨ 48 ≤ off ∧ off + n ≤ 56 ∨ 240 ≤ off) :
      readLE heap (c.sp + BitVec.ofNat 64 off) n = readLE m (c.sp + BitVec.ofNat 64 off) n := by
    refine Spend.read_same (a := c.sp + BitVec.ofNat 64 off) (size := n) (off := 0) ?_ (by simp)
      |> fun h => by simpa [word] using h
    intro b hb
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact same (off + b) (by omega) (by omega)
  exact ⟨by simpa using (field 0 8 (by decide) (by decide)).trans (by simpa using h.link),
    (field 52 4 (by decide) (by decide)).trans h.mode,
    (field 272 4 (by decide) (by decide)).trans h.kind,
    (field 280 8 (by decide) (by decide)).trans h.tx,
    (field 288 8 (by decide) (by decide)).trans h.index⟩

/-- A four-byte store and load keep the low half of a word. -/
theorem read_four (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = v &&& 0xffffffff := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  bv_decide

/-- The prologue establishes the saved words. -/
theorem Entry.slots (entry : Entry c code method s) :
    Slots c method (signingSaved s.mem c.sp s.regs) := by
  have first : readLE (signingSaved s.mem c.sp s.regs) (c.sp + 0) 8 = c.back := by
    unfold signingSaved
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.back
  rw [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at first
  refine ⟨first, ?_, ?_, ?_, ?_⟩ <;> unfold signingSaved
  · rw [read_four, entry.kind]
    bv_decide
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [read_four, entry.kind]
    bv_decide
  · repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight _ _ _).trans entry.tx
  repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact (Scan.read_eight _ _ _).trans entry.index

/-- A write to the frame and the argument slots keeps the facts of the call. -/
theorem Frame.calm (frame : Frame p H S c size) (writes : Scan.Framed m heap c.sp 296)
    (link : ∀ i < 8, heap (c.sp + word (240 + i)) = m (c.sp + word (240 + i))) :
    Calm H S c 0 m heap := by
  refine .stack frame.records (fun x off => ?_) link
  refine Changes.framed writes (List.mem_singleton_self (c.sp, 296)) x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have away := frame.off_high (off := 0) (n := 296) off (by decide)
  rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away

/-- The prologue spares the slot of the caller's link. -/
theorem saved_link {r : Nat → Word} {sp : Word} {i : Nat} (hi : i < 8) :
    signingSaved m sp r (sp + word (240 + i)) = m (sp + word (240 + i)) := by
  have spare (off n : Nat) (away : off + n ≤ 240 ∨ 248 ≤ off) (fits : off + n ≤ 296)
      (m : Memory) (v : Word) : storeLE n m (sp + BitVec.ofNat 64 off) v (sp + word (240 + i)) =
        m (sp + word (240 + i)) := by
    unfold storeLE
    refine ite_eq_right ?_
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold signingSaved
  refine (spare 52 4 (by decide) (by decide) _ _).trans ?_
  refine (spare 288 8 (by decide) (by decide) _ _).trans ?_
  refine (spare 280 8 (by decide) (by decide) _ _).trans ?_
  refine (spare 272 4 (by decide) (by decide) _ _).trans ?_
  refine (spare 248 8 (by decide) (by decide) _ _).trans ?_
  exact spare 0 8 (by decide) (by decide) _ _

/-- The number of inputs and outputs is small. -/
theorem Env.counts (env : Env p H S c code m) :
    Spend.TxRead.count m (c.tx + 8) ≤ 2 ^ 61 ∧ Spend.TxRead.count m (c.tx + 32) ≤ 2 ^ 61 := by
  have ins := env.tx.ins.1
  have outs := env.tx.outs.1
  omega

end BtcLean.Impl.ISA.RV64.Legacy
