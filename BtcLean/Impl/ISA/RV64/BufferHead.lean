import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.BufferStage
import BtcLean.Impl.ISA.RV64.Served

/-!
  # A Go routine and an object of its caller on RV64

  The methods of bytes.Buffer get the address of the buffer. They load and
  store its fields while they also use their own frame.

  Checked claims:
  * The known fields survive a store to the frame and every call that spares
    the object.
  * A store to a field keeps the other known fields.
-/

namespace BtcLean.Impl.ISA.RV64.Buffer

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Method (Kept Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine with the frame at `sp` between two calls, and the object of
`n` bytes at `o` with the known fields `E`. The routine may write the object. -/
structure Handles (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat)
    (o : Word) (n : Nat) (E : Fields) (m : Memory) : Prop where
  /-- The frame and its known words. -/
  stage : Stage p H L rs sp g depth I start first l cost m
  /-- The routine may write the object. -/
  own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m
  /-- The object is among the changes of the routine. -/
  mine : (o, n) ∈ rs
  /-- The object is aligned. -/
  lined : o.toNat % 8 = 0
  /-- The known fields. -/
  holds : Holds m o E
  /-- They lie in the object. -/
  inside : ∀ q ∈ E, q.1 + q.2.1 ≤ n

namespace Handles

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g o w x link base pc : Word} {depth cost more k n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' E F : Fields} {code : Array (BitVec 8)} {r : Nat → Word}
  {post : State → Prop}

/-- The routine may write more objects than it does. -/
theorem widen (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (sub : ∀ r ∈ rs, r ∈ qs) : Handles p H L qs sp g depth I start first l cost o n E m :=
  { b with
    stage := b.stage.widen sub
    mine := sub _ b.mine }

/-- Some known words and fields are no longer needed. -/
theorem forget (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (words : ∀ q ∈ l', q ∈ l) (fields : ∀ q ∈ F, q ∈ E) :
    Handles p H L rs sp g depth I start first l' cost o n F m :=
  { b with
    stage := b.stage.forget words
    holds := fun q mem => b.holds q (fields q mem)
    inside := fun q mem => b.inside q (fields q mem) }

/-- The current memory can serve as the one at the entry. -/
theorem rebase (b : Handles p H L rs sp g depth I start first l cost o n E m) :
    Handles p H L rs sp g depth I start m l 0 o n E m := { b with stage := b.stage.rebase }

/-- The steps before a rebase and those after it. -/
theorem join (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (c : Handles p H L rs sp g depth I start m l' more o n F heap) :
    Handles p H L rs sp g depth I start first l' (cost + more) o n F heap :=
  { c with stage := b.stage.join c.stage }

/-- The object as a slice that a callee may read. -/
theorem source (b : Handles p H L rs sp g depth I start first l cost o n E m) :
    Source p H ⟨sp, depth, L.top⟩ m o n := ⟨b.own.read, b.own.safe, b.own.off⟩

/-- A known field of the object. -/
theorem field (b : Handles p H L rs sp g depth I start first l cost o n E m) {off : Nat}
    (mem : (off, k, x) ∈ E) : readLE m (o + word off) k = x := b.holds _ mem

/-- The first field of the object. -/
theorem front (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (mem : (0, k, x) ∈ E) : readLE m o k = x := by
  simpa [word] using b.holds _ mem

/-- An aligned part of the object. -/
theorem even (b : Handles p H L rs sp g depth I start first l cost o n E m) (off k : Nat)
    (at_ : off % k = 0) (divides : k ∣ 8) : (o + word off).toNat % k = 0 := by
  have wrap : k ∣ 2 ^ 64 := divides.trans (by decide)
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ wrap, Nat.add_mod,
    Nat.mod_mod_of_dvd _ wrap, at_,
    Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_of_mod_eq_zero b.lined)), Nat.zero_mod]

/-- A field of the object can be read. -/
theorem get (b : Handles p H L rs sp g depth I start first l cost o n E m) (off k : Nat)
    (fits : off + k ≤ n) (at_ : off % k = 0) (divides : k ∣ 8) :
    DataAccess p.readable (o + word off) k :=
  ⟨b.even off k at_ divides, b.own.read.field off k fits⟩

/-- The first field can be read. -/
theorem top (b : Handles p H L rs sp g depth I start first l cost o n E m) (k : Nat)
    (fits : 0 + k ≤ n) (divides : k ∣ 8) : DataAccess p.readable o k := by
  simpa [word] using b.get 0 k fits (Nat.zero_mod k) divides

/-- Steps that write only the frame and new objects. -/
theorem turn (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (next : Stage p H L [] sp g depth I start m l' more heap) :
    Handles p H L rs sp g depth I start first l' (cost + more) o n E heap where
  stage := b.stage.join (next.widen nofun)
  own := b.own.after next.effect.grown
  mine := b.mine
  lined := b.lined
  holds q mem := (next.effect.read (b.own.safe.field q.1 q.2.1 (b.inside q mem)) fun r one =>
    (b.stage.kept.clear b.source r one).field q.1 q.2.1 (b.inside q mem)).trans (b.holds q mem)
  inside := b.inside

/-- A stage that starts here and writes only the frame. -/
private theorem alone (b : Handles p H L rs sp g depth I start first l cost o n E m) :
    Stage p H L [] sp g depth I start m l 0 m := ⟨b.stage.kept, .refl⟩

/-- The routine stores a word to its frame and continues with its code in
place. -/
theorem put (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first ((off, k, x) :: l) cost o n E q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post :=
  b.alone.put text off k avoid fits value fun q next => run q (b.turn next)

/-- The routine stores a value to its frame that it does not need again. -/
theorem lose (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n E q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post :=
  b.alone.lose text off k avoid fits fun q next => run q (b.turn next)

/-- The prologue stores the return address in the first word of the frame. -/
theorem saveLink (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (run : ∀ q, Handles p H L rs sp g depth I start first ((0, 8, link) :: l) cost o n E q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp link⟩ post :=
  b.alone.saveLink text avoid fits fun q next => run q (b.turn next)

/-- The routine stores a field of the object and continues with its code in
place. -/
theorem fill (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid E [(off, k)] n)
    (fits : off + k ≤ n) (at_ : off % k = 0) (divides : k ∣ 8)
    (value : ∀ q, readLE (storeLE k q (o + word off) w) (o + word off) k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n ((off, k, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (o + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (o + word off) w⟩ post := by
  have filled : Filled o n m E m := ⟨fun _ _ => rfl, b.inside, b.holds⟩
  have next := filled.store (w := w) b.own.write.1 off k avoid fits (value m)
  refine b.stage.store text b.own b.mine off k rfl fits (b.even off k at_ divides)
    fun q eq stage e text =>
      run q ⟨stage, b.own.after e.grown, b.mine, b.lined, ?_, next.inside⟩ text
  rw [eq]
  exact next.holds

/-- The routine stores the first field. -/
theorem fillBase (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (text : Linked p I start (base, code)) (k : Nat) (avoid : Avoid E [(0, k)] n)
    (fits : 0 + k ≤ n) (divides : k ∣ 8) (value : ∀ q, readLE (storeLE k q o w) o k = x)
    (run : ∀ q, Handles p H L rs sp g depth I start first l cost o n ((0, k, x) :: E) q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable o k ∧ CheckedArrives p ⟨pc, r, storeLE k m o w⟩ post := by
  have zero : o + word 0 = o := BitVec.add_zero _
  have done := b.fill (w := w) (x := x) (pc := pc) (r := r) text 0 k avoid fits (Nat.zero_mod k)
    divides (by rw [zero]; exact value) run
  rwa [zero] at done

end Handles

/-- `part% b off k x` is the fact that the object holds `x` in its field of `k`
bytes at the offset `off`. -/
macro (name := partWord) "part% " b:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Handles.field $b (off := $off) (by field_mem))

/-- `known% b off k x` is the fact that a load of `k` bytes at the offset `off`
of the frame gives the known word `x`. -/
macro (name := knownWord) "known% " b:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Kept.holds (Stage.kept (Handles.stage $b))
    ($off, $k, $x) (by field_mem))

/-- `head_put code b text off x` continues after a store of 8 bytes to the offset
`off` of the frame. The word there reads back as `x`. -/
macro (name := headPut) "head_put " code:ident b:ident text:ident off:num x:term:max : tactic =>
  `(tactic| (
    refine Handles.put $b $code $off 8 (x := $x) (of_decide_eq_true rfl) (by decide)
      (fun q => Method.read_word _ _ q) fun _ $b $text => ?_))

/-- `head_fill code b text off x` continues after a store of 8 bytes to the field
at the offset `off` of the object. The field reads back as `x`. -/
macro (name := headFill) "head_fill " code:ident b:ident text:ident off:num x:term:max : tactic =>
  `(tactic| (
    refine Handles.fill $b $code $off 8 (x := $x) (of_decide_eq_true rfl) (by decide) (by decide)
      (by decide) (fun q => Method.read_word _ _ q) fun _ $b $text => ?_))

/-- `head_forget b l E` keeps only the known words `l` and the known fields `E`. -/
macro (name := headForget) "head_forget " b:ident l:term:max E:term:max : tactic =>
  `(tactic| (
    have $b := Handles.forget (l' := $l) (F := $E) $b (by
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _) (by
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _)))

/-- `head_open code b text run F K back` runs the prologue of a routine with a
frame of `F` bytes that compares the address `K` of its frame with the stack
bound. The fact `back` gives the return address. -/
macro (name := headOpen) "head_open " code:ident b:ident text:ident run:ident F:num K:num
    back:ident : tactic =>
  `(tactic| (
    have low := (Kept.guard (k := $K) (Stage.kept (Handles.stage $b)) (by decide) (by decide)).1
    rv_step $text:ident $run:ident [Runs.thread $run]
    refine ⟨⟨(GoFrame.guard (Kept.frame (Stage.kept (Handles.stage $b)))).1,
      (GoFrame.guard (Kept.frame (Stage.kept (Handles.stage $b)))).2.1⟩, ?_⟩
    have pass : decide ((readLE _ (_ + 16) 8).toNat < (_ + word $K : Word).toNat) = true :=
      decide_eq_true low
    erw [ite_eq_left pass]
    clear low pass
    have down : (word $F + -$F : Word) = 0 := by decide
    rv_step $text:ident $run:ident [$back:term, down]
    refine Handles.saveLink $b $code (of_decide_eq_true rfl) (by decide) fun _ $b $text => ?_
    rv_step $text:ident $run:ident [$back:term, down]
    refine Handles.saveLink (Handles.forget (l' := []) $b nofun fun _ mem => mem) $code
      (of_decide_eq_true rfl) (by decide) fun _ $b $text => ?_
    clear down))

end BtcLean.Impl.ISA.RV64.Buffer
