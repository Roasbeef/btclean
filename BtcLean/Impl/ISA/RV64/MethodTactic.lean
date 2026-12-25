import BtcLean.Impl.ISA.RV64.MethodStage

/-!
  # Steps of a stack method on RV64

  The tactics of this module run a block up to its next store or branch and
  state the result in terms of the frame. They work on a goal about a checked
  path from a known counter.

  Checked claims:
  * The stack bound allows the frame, so the routine never asks for more stack.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open Lean
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An address without a displacement. -/
theorem add_zero_word (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The sum with zero on the left. -/
theorem zero_add_word (x : Word) : 0 + x = x := BitVec.zero_add x

/-- An 8-byte word reads back as it was stored. -/
theorem read_word (w a : Word) (q : Memory) : readLE (storeLE 8 q a w) a 8 = w :=
  Scan.read_eight _ _ _

namespace Kept

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g link base pc : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {r : Nat → Word}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- The prologue stores the return address in the first word of the frame. -/
theorem saveLink (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (run : ∀ q, Kept p H L sp g depth I start first ((0, 8, link) :: l) cost q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp link⟩ post := by
  have next := h.put (pc := pc) (r := r) (w := link) text 0 8 (x := link) avoid
    ⟨.inl (by omega), rfl, by decide, by decide⟩ (fun q => read_word _ _ q) run
  rwa [show sp + word 0 = sp from BitVec.add_zero sp] at next

/-- The epilogue loads the return address from there. -/
theorem saved (h : Kept p H L sp g depth I start first l cost m) (mem : (0, 8, link) ∈ l) :
    readLE m sp 8 = link ∧ DataAccess p.readable sp 8 := by
  have value := h.holds _ mem
  have read := h.get 0 8 (h.inside _ mem) rfl (by decide) (by decide)
  rw [show sp + word 0 = sp from BitVec.add_zero sp] at value read
  exact ⟨value, read⟩

end Kept

/-- `rv_known% h off k x` is the fact that a load of `k` bytes at the offset
`off` of the frame gives the known word `x`. -/
macro (name := knownWord) "rv_known% " h:ident off:num k:num x:term:max : term =>
  `(show readLE _ (_ + $off) $k = $x from Kept.holds $h ($off, $k, $x) (by field_mem))

/-- `rv_step text joins run [facts]` runs the code up to the next branch or
store, or up to one of the offsets `joins`. It replaces the words that the
routine loads. -/
macro (name := rvStep) "rv_step " text:ident joins:num* run:ident
    " [" facts:Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    rv_block $text $joins*
    try simp only [zero_add_word, add_zero_word, Runs.stack $run, BitVec.add_assoc,
      BitVec.reduceAdd, $facts,*]))

/-- `rv_put code h text off x value` continues after a store of 8 bytes to the
offset `off` of the frame. The word there reads back as `x`. -/
macro (name := rvPut) "rv_put " code:ident h:ident text:ident off:num x:term:max
    value:term:max : tactic =>
  `(tactic| (
    refine Kept.put $h $code $off 8 (x := $x) (of_decide_eq_true rfl) (by decide)
      (fun q => Eq.trans (read_word _ _ q) $value) fun _ $h $text => ?_))

/-- `rv_save code h text run F back` runs the prologue of a routine with a frame
of `F` bytes from the first store on. The fact `back` gives the return
address. -/
macro (name := rvSave) "rv_save " code:ident h:ident text:ident run:ident F:num back:ident :
    tactic =>
  `(tactic| (
    have down : (word $F + -$F : Word) = 0 := by decide
    rv_step $text:ident $run:ident [$back:term, down]
    refine Kept.saveLink $h $code (of_decide_eq_true rfl) (by decide) fun _ $h $text => ?_
    rv_step $text:ident $run:ident [$back:term, down]
    refine Kept.saveLink (Kept.forget (l' := []) $h nofun) $code (of_decide_eq_true rfl) (by decide)
      fun _ $h $text => ?_
    clear down))

/-- `rv_open code h text run F K back` runs the prologue of a routine that also
compares the address `K` of its frame with the stack bound. -/
macro (name := rvOpen) "rv_open " code:ident h:ident text:ident run:ident F:num K:num back:ident :
    tactic =>
  `(tactic| (
    have low := (Kept.guard (k := $K) $h (by decide) (by decide)).1
    rv_step $text:ident $run:ident [Runs.thread $run]
    refine ⟨⟨(GoFrame.guard (Kept.frame $h)).1, (GoFrame.guard (Kept.frame $h)).2.1⟩, ?_⟩
    have pass : decide ((readLE _ (_ + 16) 8).toNat < (_ + word $K : Word).toNat) = true :=
      decide_eq_true low
    erw [ite_eq_left pass]
    clear low pass
    rv_save $code $h $text $run $F $back))

/-- `rv_forget h l` keeps only the known words `l`. -/
macro (name := rvForget) "rv_forget " h:ident l:term:max : tactic =>
  `(tactic| (
    have $h := Kept.forget (l' := $l) $h (by
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _)))

end BtcLean.Impl.ISA.RV64.Method
