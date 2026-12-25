import BtcLean.Impl.ISA.X86.MultisigExtra
import BtcLean.Impl.ISA.X86.MultisigTaken

/-!
  # The memory of the walk in btcd's opcodeCheckMultiSig on x86-64

  The walk over the keys reads both tables and the script code. It writes its
  frame and the two marks in the signature records.

  Checked claims:
  * A block of the opcode and a call of a function with its own proof keep the
    facts of the walk.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory facts of the walk. -/
structure Walked (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost : Nat) (l : Fields)
    (m : Memory) : Prop where
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start first c.below (c.ops + c.keys.length) cost l m
  /-- The tables. -/
  tables : Tables p H I sp depth c flags t.keys t.sigs t.recs m
  /-- The script code. -/
  coded : Scripted p H sp depth t.recs t.src t.cap t.code m
  /-- The opcode got every record after its entry. -/
  young : ∀ rec ∈ t.recs, Placed H sp first rec 32

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp ret base : Word} {depth n : Nat}
  {c : Call} {cost more : Nat} {flags : Script.Flags} {start first m heap : Memory} {l l' : Fields}
  {t : Taken} {u : State}

/-- The end of a block that keeps the words of the buffers. -/
theorem Walked.finish (h : Walked p H I sp depth c flags start first t cost l m)
    (k : Kept p H layout sp c.thread depth I start m (l' ++ buffers (saved m sp)) more heap) :
    Walked p H I sp depth c flags start first t (cost + more) l' heap := by
  have ⟨paused, spent⟩ := h.paused.finish k
  exact ⟨paused, tables_far h.tables h.paused.lower spent far_frame,
    scripted_frame h.coded h.paused.frame spent, h.young⟩

/-- Some known words are no longer needed. -/
theorem Walked.forget (h : Walked p H I sp depth c flags start first t cost l m)
    (sub : ∀ q ∈ l', q ∈ l) : Walked p H I sp depth c flags start first t cost l' m :=
  { h with paused := h.paused.forget sub }

/-- A higher bound on the heap use. -/
theorem Walked.weaken (h : Walked p H I sp depth c flags start first t cost l m)
    (le : cost ≤ more) : Walked p H I sp depth c flags start first t more l m :=
  { h with paused := h.paused.weaken le }

/-- The call of a function that writes only its argument slots, apart from the
runtime. -/
theorem Walked.replied (h : Walked p H I sp depth c flags start first t cost l m)
    (at_ : Enters base ret sp c.thread m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4 + 8, n)] more u.mem heap)
    (avoid : Avoid (l ++ buffers (saved m sp)) [(0, n)] layout.top) (fits : n ≤ 592) :
    Kept p H layout sp c.thread depth I start m (l ++ buffers (saved m sp)) (0 + (0 + more)) heap ∧
      Walked p H I sp depth c flags start first t (cost + more) l heap := by
  have k0 := h.paused.begin.entered at_ deep
  have k1 := k0.join (k0.rebase.replied at_ deep e avoid fits)
  exact ⟨k1, (h.finish k1).weaken (by omega)⟩

/-- A signature record lies outside the whole frame. -/
theorem Walked.record {rec : Word} (h : Walked p H I sp depth c flags start first t cost l m)
    (mem : rec ∈ t.recs) : GoOwned p H ⟨sp, depth, layout.top⟩ I rec 32 m := by
  have own := (h.tables.blocks rec mem).own
  have away := (h.tables.away rec mem).flip
  have low : H.floor + depth ≤ sp.toNat := h.paused.frame.held.deep
  refine { own with off := ⟨own.off.1, fun i hi => ?_⟩ }
  have one := own.off.2 i hi
  have two := away i hi
  have bound := (rec + BitVec.ofNat 64 i - sp).isLt
  unfold StackArea.Off at one ⊢
  dsimp only at one ⊢
  change depth + 640 ≤ _
  rw [show rec + BitVec.ofNat 64 i - (sp - word depth) = rec + BitVec.ofNat 64 i - sp + word depth
    by ring] at one ⊢
  rw [BitVec.toNat_add, word_nat (by omega)] at one ⊢
  omega

end BtcLean.Impl.ISA.X86.Multisig
