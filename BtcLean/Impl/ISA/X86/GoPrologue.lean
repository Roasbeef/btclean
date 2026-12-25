import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The prologue of a Go routine on x86-64

  Every Go routine compares its stack pointer with the stack bound, saves the
  frame pointer of its caller and moves the stack pointer. A routine with a
  larger frame compares an address below its stack pointer.

  Checked claims:
  * The stack bound allows the frame, so the routine never asks for more stack.
  * A spilled argument that is not used later needs no value.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {pc base x fs : Word}
  {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {post : State → Prop}

/-- The place of the saved frame pointer. -/
theorem below_frame (a : Word) (n : Nat) : a + word (n + 8) - 8 = a + word n := by
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

/-- The stack pointer after the prologue. -/
theorem below_words' (a : Word) (n : Nat) : a + word n - word n = a := BitVec.add_sub_cancel _ _

/-- The stack bound is below the stack pointer at the entry. -/
theorem Kept.above (h : Kept p H L sp g depth I start first l cost m) (low : k < L.top)
    (some' : 0 < k) : (readLE m (g + 16) 8).toNat < (sp + word k).toNat := by
  have := h.guard low
  omega

/-- The stack bound is below the lowest address that the routine tests. -/
theorem Kept.beyond {j : Nat} (h : Kept p H L sp g depth I start first l cost m) (low : k < L.top)
    (small : j < k) : (readLE m (g + 16) 8).toNat < (sp + word k + -word j).toNat := by
  have bound := h.guard low
  rw [← BitVec.sub_eq_add_neg]
  have eq : (sp + word k - word j).toNat = (sp + word k).toNat - j :=
    StackArea.below_nat (by omega)
  omega

/-- The routine spills a value that it does not use later. -/
theorem Kept.spill (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k)
    (run : ∀ q, Kept p H L sp g depth I start first l cost q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) x, fs⟩ post := by
  have next := (h.save (w := x) off k avoid fits rfl).forget (l' := l)
    fun _ => List.mem_cons_of_mem _
  exact ⟨h.grant user off k fits.inside, run _ next (text.now next.frame)⟩

/-- `go_spill user code h text off k` continues after a store of a value that
the routine does not use later. -/
macro (name := goSpill) "go_spill " user:ident code:ident h:ident text:ident off:num k:num :
    tactic =>
  `(tactic| (
    refine Kept.spill $user $h $code $off $k (of_decide_eq_true rfl) (by decide)
      fun _ $h $text => ?_))

/-- `go_open user code h text run F B down l` runs the prologue of a routine
whose return address lies at the offset `F` of its frame. The frame pointer of
the caller goes to the offset `B`. The routine keeps the known words `l`. -/
macro (name := goOpen) "go_open " user:ident code:ident h:ident text:ident run:ident F:num B:num
    l:term:max : tactic =>
  `(tactic| (
    have low := Kept.above (k := $F) $h (by decide) (by decide)
    have bp : ∀ a : Word, a + word $F - 8 = a + word $B := fun a => below_frame a $B
    have down : ∀ a : Word, a + word $B - word $B = a := fun a => below_words' a $B
    x86_block $text
    simp only [zero_add_word, Runs.stack $run, Runs.thread $run]
    refine ⟨Canonical.read $user (GoFrame.guard (Kept.frame $h)).2.1, ?_⟩
    erw [ite_eq_right (Execute.above low)]
    x86_block $text
    simp only [Runs.stack $run, bp]
    refine Kept.put $user $h $code $B 8 (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ $h $text => ?_
    go_forget $h $l
    x86_block $text
    simp only [zero_add_word, add_zero_word, show ∀ a : Word, a + word $B - ($B : Word) = a from
      down]
    clear low bp down))

/-- `go_deep user code h text run F B J l` is `go_open` for a routine that
compares the address `J` bytes below its stack pointer with the stack bound. -/
macro (name := goDeep) "go_deep " user:ident code:ident h:ident text:ident run:ident F:num B:num
    J:num l:term:max : tactic =>
  `(tactic| (
    have low := Kept.beyond (k := $F) (j := $J) $h (by decide) (by decide)
    have bp : ∀ a : Word, a + word $F - 8 = a + word $B := fun a => below_frame a $B
    have down : ∀ a : Word, a + word $B - word $B = a := fun a => below_words' a $B
    x86_block $text
    simp only [zero_add_word, Runs.stack $run, Runs.thread $run]
    refine ⟨Canonical.read $user (GoFrame.guard (Kept.frame $h)).2.1, ?_⟩
    erw [ite_eq_right (Execute.above low)]
    x86_block $text
    simp only [Runs.stack $run, bp]
    refine Kept.put $user $h $code $B 8 (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ $h $text => ?_
    go_forget $h $l
    x86_block $text
    simp only [zero_add_word, add_zero_word, show ∀ a : Word, a + word $B - ($B : Word) = a from
      down]
    clear low bp down))

end BtcLean.Impl.ISA.X86
