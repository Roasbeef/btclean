import BtcLean.Impl.ISA.ObjectSeat
import BtcLean.Impl.ISA.X86.SigHashesTools

/-!
  # The state of btcd's newTxSigHashes on x86-64

  newTxSigHashes allocates an object with eight hashes. After each call it
  moves the hash from the result area to its frame and from there to the
  object. This module gives the state between two calls and the rules for the
  vector moves.

  Checked claims:
  * A vector move to the frame or to the object keeps the other known words.
  * A CALL keeps all facts.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

/-- The linked address of the function. -/
abbrev body : Word := btcdAMD64NewTxSigHashesBodyBase

/-- The parts of the stack that the function may change: its frame, and the
spill slots above the return address. -/
abbrev bodyArea : List (Nat × Nat) := [(0, 288), (288, 32)]

/-- The words that the function keeps after the scan of the inputs: its
arguments, the result, and the two flag bytes that tell which hashes are needed. -/
abbrev bodyFields (link tx ptr len cap o v0 v1 : Word) : Fields :=
  [(264, 8, o), (288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (130, 1, v1 &&& 0xff),
    (131, 1, v0 &&& 0xff), (280, 8, link)]

/-- The state of newTxSigHashes with the control state `c`, which is a program
counter or a call. The frame has the known words `l`, and the result at `o` has
the known words `known`. -/
structure Filling (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o : Word) (c : State → Prop) (l known : Fields) (cost : Nat) (s : State) :
    Prop where
  /-- The control state. -/
  run : c s
  /-- The frame and the result. -/
  seat : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost s.mem

variable {p : Permissions} {H : GoHeap} {sp g o a a' b w w' x base : Word} {depth cost more k : Nat}
  {I : Word → Prop} {start m : Memory} {l l' known known' : Fields} {s t : State}
  {code : Array (BitVec 8)} {post : State → Prop} {c d : State → Prop}

/-- One store to the frame. -/
theorem seatOne {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] 320)
    (fits : Within [(off, k)] bodyArea)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256
      ((off, k, x) :: l) known cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + k ≤ 320 := by decide) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨user.write (h.locals.frame.held.high h.locals.frame.held.write inner), run _ next
    (linked.now next.locals.frame)⟩

/-- A vector move to the frame. -/
theorem seatPair {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost m)
    (linked : Linked p I start (base, code)) (off : Nat) (at_ : a = sp + word off)
    (next : a' = sp + word (off + 8)) (avoid : Avoid l [(off, 16)] 320)
    (fits : Within [(off, 16)] bodyArea)
    (run : ∀ q, ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256
      ((off, 8, w) :: (off + 8, 8, w') :: l) known cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) (inner : off + 16 ≤ 320 := by decide) :
    UserSpan p.writable a 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a w) a' w', fs⟩ post := by
  subst at_ next
  have done := h.savePair (w := w) (w' := w') off avoid fits inner
  exact ⟨user.write (h.locals.frame.held.high h.locals.frame.held.write inner), run _ done
    (linked.now done.locals.frame)⟩

/-- A vector move to the result. -/
theorem objectPair {pc fs : Word} {r : Nat → Word} {f : Flags} (user : Canonical p)
    (h : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known cost m)
    (linked : Linked p I start (base, code)) (off : Nat) (at_ : a = o + word off)
    (next : a' = o + word (off + 8)) (avoid : Avoid known [(off, 16)] 256)
    (run : ∀ q, ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256
      l ((off, 8, w) :: (off + 8, 8, w') :: known) cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) (inner : off + 16 ≤ 256 := by decide) :
    UserSpan p.writable a 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a w) a' w', fs⟩ post := by
  subst at_ next
  have done := h.fillPair (w := w) (w' := w') off avoid inner
  exact ⟨user.write (h.object.write.field off 16 inner), run _ done
    (linked.now done.locals.frame)⟩

namespace Filling

local notation "At" => Filling p H sp g depth I start o

/-- A word of the frame can be read. -/
theorem get (h : At c l known cost s) (user : Canonical p) {q : Word}
    (fits : q.toNat + k ≤ 320) : UserSpan p.readable (sp + q) k :=
  view user h.seat.locals.frame fits

/-- A known word of the frame. -/
theorem know (h : At c l known cost s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- Some known words are no longer needed. -/
theorem forget (h : At c l known cost s) (sub : ∀ q ∈ l', q ∈ l)
    (sub' : ∀ q ∈ known', q ∈ known) : At c l' known' cost s :=
  { h with seat := h.seat.forget sub sub' }

/-- The state after a CALL. -/
theorem asked (h : ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 l known
      cost m) (deep : 8 ≤ depth) (at_ : Enters a b sp g m t) (canonical : b.toNat < 2 ^ 47) :
    At (Calls a b sp g) l known cost t := by
  refine ⟨.of at_ canonical, ?_⟩
  rw [at_.2]
  exact h.step (rs := []) (more := 0) (pushed h.locals.frame deep)
    (fun q mem => ⟨h.locals.inside q mem, fun _ no => by cases no⟩)
    (fun _ no => by cases no) fun _ no => by cases no

end Filling

/-- One more known word outside an area. -/
theorem avoidCons {q : Nat × Nat × Word} {rs : List (Nat × Nat)} {top : Nat}
    (one : q.1 + q.2.1 ≤ top ∧ ∀ r ∈ rs, r.1 + r.2 ≤ top ∧
      (r.1 + r.2 ≤ q.1 ∨ q.1 + q.2.1 ≤ r.1))
    (h : Avoid l rs top) : Avoid (q :: l) rs top := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  exacts [one, h f mem]

/-- Words outside an area are outside its parts. -/
theorem avoidPart {off n c k top : Nat} (h : Avoid l [(off, n)] top) (low : off ≤ c)
    (high : c + k ≤ off + n) : Avoid l [(c, k)] top := by
  intro f mem
  obtain ⟨le, gap⟩ := h f mem
  have gap := gap _ (List.mem_singleton_self _)
  refine ⟨le, fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  dsimp only at gap ⊢
  omega

set_option hygiene false in
/-- The known words of the result are outside the next move. A list of unknown length has the
hypothesis `free`. -/
macro "away" : tactic =>
  `(tactic| first
    | exact of_decide_eq_true rfl
    | (repeat refine avoidCons ⟨by dsimp only; omega, fun r one => by
        obtain rfl := List.mem_singleton.mp one
        dsimp only
        omega⟩ ?_
       exact avoidPart free (by decide) (by decide)))

/-- Two forms of one address in the frame or in the result. -/
macro (name := sameAt) "same_at" : tactic => `(tactic| first | rfl | (simp only [word]; bv_decide))

/-- The sums of the literals in an address. -/
macro "sums " run:ident : tactic =>
  `(tactic|
    (simp only [zeroAdd, addZero, ($run).stack]
     simp only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]))

set_option hygiene false in
/-- Move the first 16 bytes at the stack pointer to the offset `c` of the frame. -/
macro "move_top " c:num : tactic =>
  `(tactic|
    (x86_block text
     sums run
     simp only [
       show readLE _ sp 8 = w 0 by simpa [word] using seat.locals.holds (0, 8, w 0) (by simp),
       show readLE _ (sp + 8#64) 8 = w 1 from seat.locals.holds (8, 8, w 1) (by simp)]
     refine ⟨by simpa [word] using (view user (o := 0) (n := 16) seat.locals.frame
       (by change _ ≤ 320; decide)), seatPair user seat code $c (by same_at) (by same_at)
         (of_decide_eq_true rfl) (by decide) fun m0 seat text => ?_⟩))

set_option hygiene false in
/-- The words `i` and `j` from the offsets `a` and `b` of the frame go to its offset `c`. -/
macro "to_frame " a:num b:num c:num i:num j:num : tactic =>
  `(tactic|
    (simp only [show readLE _ (sp + BitVec.ofNat 64 $a) 8 = w $i from
         seat.locals.holds ($a, 8, w $i) (by simp),
       show readLE _ (sp + BitVec.ofNat 64 $b) 8 = w $j from
         seat.locals.holds ($b, 8, w $j) (by simp)]
     refine ⟨view user (o := $a) (n := 16) seat.locals.frame (by change _ ≤ 320; decide),
       seatPair user seat code $c (by same_at) (by same_at)
         (of_decide_eq_true rfl) (by decide) fun m0 seat text => ?_⟩))

set_option hygiene false in
/-- The words `i` and `j` from the offsets `a` and `b` of the frame go to the offset `c` of the
result. -/
macro "to_result " a:num b:num c:num i:num j:num : tactic =>
  `(tactic|
    (simp only [show readLE _ (sp + BitVec.ofNat 64 $a) 8 = w $i from
         seat.locals.holds ($a, 8, w $i) (by simp),
       show readLE _ (sp + BitVec.ofNat 64 $b) 8 = w $j from
         seat.locals.holds ($b, 8, w $j) (by simp)]
     refine ⟨view user (o := $a) (n := 16) seat.locals.frame (by change _ ≤ 320; decide),
       objectPair user seat code $c (by same_at) (by same_at) (by away)
         fun m0 seat text => ?_⟩))

set_option hygiene false in
/-- Run the instructions of a move in the frame. -/
macro "move_frame " a:num b:num c:num i:num j:num : tactic =>
  `(tactic| (x86_block text; sums run; to_frame $a $b $c $i $j))

set_option hygiene false in
/-- Run the instructions of a move to the result. -/
macro "move_result " a:num b:num c:num i:num j:num : tactic =>
  `(tactic| (x86_block text; sums run; to_result $a $b $c $i $j))

end BtcLean.Impl.ISA.X86.SigHashes
