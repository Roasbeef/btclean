import BtcLean.Impl.ISA.X86.PayToHashTrail

/-!
  # A new object joins the inputs of a P2SH spend on x86-64

  Checked claims:
  * The bytes of an object that one opcode made are inputs of the later ones.
  * The state between two opcodes with the items of its stack survives this
    change.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Cursor Since Passed Ready loopArea Around Stepped)
open BtcLean.Impl.ISA.X86.NewEngine (ParseInput)

variable {p : Permissions} {H : GoHeap} {vm main o x old g pair data cap room : Word}
  {i j n cost depth : Nat} {I J : Word → Prop} {start m heap : Memory} {k : Site}
  {c : Cursor} {t : State} {bytes : List UInt8} {xs : List (List UInt8)}

/-- The inputs and the bytes of one more object. -/
def With (I : Word → Prop) (o : Word) (n : Nat) (x : Word) : Prop := I x ∨ (x - o).toNat < n

/-- A byte of the object is one of its places. -/
theorem of_span {P : Word → Prop} (span : Span P o n) (at_ : (x - o).toNat < n) : P x := by
  have := span.2 _ at_
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The object is a range of inputs now. -/
theorem With.span (room : o.toNat + n ≤ 2 ^ 64) : Span (With I o n) o n := by
  refine ⟨room, fun i hi => .inr ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A script stays selected. -/
theorem script_mono (h : ParseInput p (Around I old) m old g data cap bytes)
    (more : ∀ x, I x → J x) : ParseInput p (Around J old) m old g data cap bytes :=
  { h with backing := h.backing.mono fun x r => r.imp_left (more x) }

/-- The premises of the loop with one more input. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.World.adopt
    (w : World p H I m old g vm pair main depth) (own : GoOwned p H (loopArea old depth) J o n m)
    (engine : DisjointRead vm 440 o n) (items : DisjointRead main (24 * 1003) o n)
    (script : ParseInput p (Around I old) m old g data cap bytes) :
    World p H (With I o n) m old g vm pair main depth := by
  have at_ {b : Word} {l : Nat} (h : DisjointRead b l o n) {x : Word} (mem : (x - o).toNat < n) :
      l ≤ (x - b).toNat := of_span (P := fun x => l ≤ (x - b).toNat) ⟨own.read.1, h⟩ mem
  exact w.protect (fun x mem => of_span own.off mem) (fun x mem => of_span own.safe mem)
    (fun x mem => at_ engine mem) (fun x mem => at_ items mem) script

/-- The premises of the loop at another memory of the same step, which has a new
object. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Passed.adopt (h : Passed p H I k c t)
    (own : GoOwned p H (loopArea k.old k.depth) J o n t.mem)
    (engine : DisjointRead k.vm 440 o n) (items : DisjointRead k.main (24 * 1003) o n) :
    Passed p H (With I o n) k c t :=
  ⟨h.world.adopt own engine items h.script, script_mono h.script fun _ => .inl, h.step.rebase⟩

/-- These items are on the main stack. -/
def On (p : Permissions) (I : Word → Prop) (k : Site) (c : Cursor) (xs : List (List UInt8))
    (m : Memory) : Prop := c.items = xs.length ∧ Stack p I k.main xs m

/-- The state after an opcode when a new object holds its result. -/
def Went (p : Permissions) (H : GoHeap) (I : Word → Prop) (k : Site) (c : Cursor)
    (xs : List (List UInt8)) (cost : Nat) (m : Memory) (t : State) : Prop :=
  ∃ J, Passed p H J k c t ∧ On p J k c xs t.mem ∧ Trail p H k.vm I J cost m t.mem

/-- An opcode left a new item in the slot above `xs`. -/
theorem Went.new {before : Memory} (h : Passed p H I k c t)
    (trail : Trail p H k.vm I I cost before t.mem)
    (stack : Stack p I k.main xs t.mem) (size : c.items = xs.length + 1)
    (header : SliceAt t.mem (k.main + word (24 * xs.length)) o (word bytes.length) room)
    (cap : bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (new : New p H o bytes.length m t.mem) (stored : Stored o bytes t.mem)
    (w : World p H I m k.old k.g k.vm k.pair k.main k.depth) :
    Went p H I k c (xs ++ [bytes]) cost before t := by
  have own := new.owned w.frame
  have more : ∀ x, I x → With I o bytes.length x := fun _ => .inl
  refine ⟨_, h.adopt own (w.engine.miss new.free).flip (w.items.miss new.free).flip,
    ⟨by simpa using size, Stack.push ?_ ?_⟩,
    ⟨more, trail.same, trail.grown, trail.engine, trail.cached⟩⟩
  · exact stack.after more (fun _ _ => rfl) fun _ _ _ => rfl
  · exact ⟨o, room, header, cap, new.read, With.span new.read.1, stored⟩

end BtcLean.Impl.ISA.X86.PayToHash
