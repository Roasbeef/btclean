import BtcLean.Impl.ISA.GoLocals
import BtcLean.Impl.ISA.RV64.TaprootJumps

/-!
  # The btcd BIP341 signature hash before it has a buffer on RV64

  The function first applies its options, checks the hash type and the index,
  and allocates the buffer. In this part it relies only on its frame.

  Checked claims:
  * An allocation gives a zero object that misses the frame, all inputs and
    all earlier objects.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The parts of the stack that the function may change: its frame and the
argument slots. The link of the caller lies between them. -/
def area : List (Nat × Nat) := [(0, 192), (200, 80)]

/-- The words that the function saves at its entry, and the options object. -/
abbrev saved (link q : Word) (v : Args) : Fields :=
  [(0, 8, link), (88, 8, q), (200, 8, v.hashes), (208, 4, typeWord v), (216, 8, v.tx),
    (224, 8, v.index), (232, 8, v.prevs), (240, 8, v.count)]

/-- The state of a routine at one program counter. The routine may change the
parts `area` of its frame. -/
structure ReadyIn (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap)
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (pc : Word) (l : Fields)
    (cost : Nat) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The frame. -/
  locals : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost s.mem

/-- The state of the signature hash itself. -/
abbrev Ready := ReadyIn 280 area

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b w x : Word}
  {depth e cost k : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {s t : State}
  {post : State → Prop} {top : Nat} {area : List (Nat × Nat)}

/-- The function stores a word in its frame and continues with its code. -/
theorem put {pc : Word} {r : Nat → Word} {code : Array (BitVec 8)} {base : Word}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area) (slot : Slot top (word off) k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, k, x) :: l) cost q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + k ≤ top := by decide) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨h.frame.grant slot, run _ next (linked.now next.frame)⟩

namespace ReadyIn

/-- An aligned word of the frame can be read. -/
theorem get (h : ReadyIn top area p H sp g depth I start first a l cost s) {q : Word}
    (slot : Slot top q k) : DataAccess p.readable (sp + q) k := h.locals.frame.get slot

/-- A known word of the frame. -/
theorem know (h : ReadyIn top area p H sp g depth I start first a l cost s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.locals.holds f mem

/-- The state needs only the memory and three registers. -/
theorem goto (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (same : t.mem = s.mem) :
    ReadyIn top area p H sp g depth I start first b l cost t :=
  ⟨at_.1, at_.2.1, at_.2.2, by rw [same]; exact h.locals⟩

/-- The function asks for a new object. -/
theorem make
    (h : ReadyIn top area p H sp g depth I start first btcdRV64NewObjectTrampolineBase l cost s)
    (texts : ∀ t ∈ texts, Linked p I start t) (k : GoType)
    (type : Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H e)
    (deep : e ≤ depth) (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = k.base)
    (avoid : Avoid l [(8, 8)] top) (room : cost + H.charge k.size ≤ H.room first)
    (next : ∀ t o, t.regs 10 = o → (k.size % 8 = 0 → o.toNat % 8 = 0) →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, k.size)] →
      (∀ i, i < k.size → ¬H.live s.mem (o + word i)) → (∀ i, i < k.size → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp + 8, 8)] (H.charge k.size) s.mem t.mem →
      ReadyIn top area p H sp g depth I start first b l (cost + H.charge k.size) t →
      Served p lib post t)
    (within : Within [(8, 8)] area := by decide) (high : 16 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.locals.frame
  refine .block (from_pc h.pc (hopObject texts s.mem s.regs frame.same)) fun u ⟨upc, regs, um⟩ => ?_
  have u1 := (regs 1 (by decide)).trans link
  have u2 := (regs 2 (by decide)).trans h.stack
  have u27 := (regs 27 (by decide)).trans h.thread
  have object := texts (btcdRV64NewObjectBase, btcdRV64NewObject) (by simp [Taproot.texts])
  have grown := h.locals.effect.grown
  refine (makes k I start u ⟨upc, by rw [um]; exact object.now frame, by rw [u1]; exact even,
      by rw [u2, u27, um]; exact frame.enter deep high⟩
    ((regs 10 (by decide)).trans arg) (by rw [um]; exact type.now frame) type.1
    (by rw [um]; have := grown.room; omega)).run
    fun t ⟨ret, align, read, write, free, live, zero, effect⟩ => ?_
  rw [um] at free effect
  rw [u2] at effect
  refine next t _ rfl align (fun r mem => ?_) free zero effect ⟨ret.1.trans u1, ret.2.1.trans u2,
    ret.2.2.trans u27, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨.fresh frame read write free live, fun i hi was => free i hi (grown.live _ was)⟩
  exact h.locals.step (os := []) (rs := [(8, 8)]) effect (fun _ no => by cases no) avoid
    within fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact high

end ReadyIn

end BtcLean.Impl.ISA.RV64.Taproot
