import BtcLean.Impl.ISA.GoLocals
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.X86.GoCalls
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.TaprootEnv

/-!
  # The btcd BIP341 signature hash before it has a buffer on x86-64

  The function first applies its options, checks the hash type and the index,
  and allocates the buffer. In this part it relies only on its frame.

  Checked claims:
  * An allocation gives a zero object that misses the frame, all inputs and
    all earlier objects.
  * A CALL keeps all facts about the frame.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The parts of the stack that the function may change: its frame and the
argument slots. The return address and the options of the caller lie between
them. -/
def area : List (Nat × Nat) := [(0, 184), (216, 56)]

/-- The words that the function saves at its entry, and the options object. -/
abbrev saved (link q : Word) (v : Args) : Fields :=
  [(184, 8, link), (88, 8, q), (216, 8, v.hashes), (224, 4, typeWord v), (232, 8, v.tx),
    (240, 8, v.index), (248, 8, v.prevs), (256, 8, v.count)]

/-- The state of a routine with the control state `c`, which is a program
counter or a call. The routine may change the parts `area` of its frame. -/
structure ReadyIn (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap)
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (c : State → Prop)
    (l : Fields) (cost : Nat) (s : State) : Prop where
  /-- The control state. -/
  run : c s
  /-- The frame. -/
  locals : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost s.mem

/-- The state of the signature hash itself. -/
abbrev Ready := ReadyIn 272 area

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b w x : Word}
  {depth e cost k : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {s t : State}
  {post : State → Prop} {top : Nat} {area : List (Nat × Nat)} {c d : State → Prop}

/-- The sums of an address computation start with a zero that `simp` keeps. -/
theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- An access without a displacement adds a zero that `simp` keeps. -/
theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The type word has only its low bits. -/
theorem clean {v : Args} :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (typeWord v)) = typeWord v := by
  rw [typeWord]
  bv_decide

/-- A word of a frame can be read. -/
theorem view {A : StackArea} {o : Word} {n : Nat} (user : Canonical p)
    (f : GoFrame p H A g I start m) (fits : o.toNat + n ≤ A.top) :
    UserSpan p.readable (A.sp + o) n := by
  have span := f.held.high (off := o.toNat) (n := n) f.held.read fits
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
  exact user.read span

/-- A word of a frame can be written. -/
theorem grant {A : StackArea} {o : Word} {n : Nat} (user : Canonical p)
    (f : GoFrame p H A g I start m) (fits : o.toNat + n ≤ A.top) :
    UserSpan p.writable (A.sp + o) n := by
  have span := f.held.high (off := o.toNat) (n := n) f.held.write fits
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
  exact user.write span

/-- The word below the frame can be written. -/
theorem below (user : Canonical p) (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (deep : 8 ≤ depth) : UserSpan p.writable (sp - 8) 8 :=
  user.write (f.held.low (k := 8) (n := 8) f.held.write deep (by dsimp only; omega))

/-- The function stores a word in its frame and continues with its code. -/
theorem put {pc fs : Word} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {base : Word}
    (user : Canonical p)
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, k, x) :: l) cost q → Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + k ≤ top := by decide) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨user.write (h.frame.held.high h.frame.held.write inner),
    run _ next (linked.now next.frame)⟩

/-- A CALL keeps the facts about the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoLocals.called {A : List (Nat × Nat)}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first A l cost m) (deep : 8 ≤ depth) :
    GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first A l cost
      (storeLE 8 m (sp - 8) b) :=
  h.step (os := []) (rs := []) (more := 0) (pushed h.frame deep) (fun _ no => by cases no)
    (fun q mem => ⟨h.inside q mem, fun _ no => by cases no⟩) (fun _ no => by cases no)
    fun _ no => by cases no

namespace ReadyIn

/-- A word of the frame can be read. -/
theorem get (h : ReadyIn top area p H sp g depth I start first c l cost s) (user : Canonical p)
    {q : Word} (fits : q.toNat + k ≤ top) : UserSpan p.readable (sp + q) k :=
  view user h.locals.frame fits

/-- A known word of the frame. -/
theorem know (h : ReadyIn top area p H sp g depth I start first c l cost s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.locals.holds f mem

/-- The state needs only the memory and the control state. -/
theorem goto (h : ReadyIn top area p H sp g depth I start first c l cost s) (at_ : d t)
    (same : t.mem = s.mem) : ReadyIn top area p H sp g depth I start first d l cost t :=
  ⟨at_, by rw [same]; exact h.locals⟩

/-- The state after a CALL. -/
theorem call (h : ReadyIn top area p H sp g depth I start first c l cost s) (deep : 8 ≤ depth)
    (at_ : Enters a b sp g s.mem t) (canonical : b.toNat < 2 ^ 47) :
    ReadyIn top area p H sp g depth I start first (Calls a b sp g) l cost t :=
  ⟨.of at_ canonical, by rw [at_.2]; exact h.locals.called deep⟩

/-- The function asks for a new object. -/
theorem make
    (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64NewObjectBase b sp g) l
      cost s) (texts : ∀ t ∈ texts, Linked p I start t) (k : GoType)
    (type : Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H e)
    (deep : 8 + e ≤ depth) (arg : s.regs 0 = k.base)
    (avoid : Avoid l [(0, 8)] top) (room : cost + H.charge k.size ≤ H.room first)
    (next : ∀ t o, t.regs 0 = o → (k.size % 8 = 0 → o.toNat % 8 = 0) →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, k.size)] →
      (∀ i, i < k.size → ¬H.live s.mem (o + word i)) → (∀ i, i < k.size → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp + word 0, 8)] (H.charge k.size) s.mem t.mem →
      ReadyIn top area p H sp g depth I start first (Runs b sp g) l (cost + H.charge k.size) t →
      Served p lib post t)
    (within : Within [(0, 8)] area := by decide) (high : 8 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.locals.frame
  have object := texts (btcdAMD64NewObjectBase, btcdAMD64NewObject) (by simp [Taproot.texts])
  have grown := h.locals.effect.grown
  refine (makes k I start s (h.run.enter frame object deep (by omega)) arg (type.now frame) type.1
    (by have := grown.room; omega)).run
    fun t ⟨ret, align, read, write, free, live, zero, effect⟩ => ?_
  have effect := h.run.effect (qs := []) frame (by omega) effect
  refine next t _ rfl align (fun r mem => ?_) free zero effect ⟨h.run.back ret, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨.fresh frame read write free live, fun i hi was => free i hi (grown.live _ was)⟩
  exact h.locals.step (os := []) (rs := [(0, 8)]) effect (fun _ no => by cases no) avoid
    within fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact high

end ReadyIn

end BtcLean.Impl.ISA.X86.Taproot
