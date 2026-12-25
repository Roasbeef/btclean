import BtcLean.Impl.ISA.X86.NumberRead
import BtcLean.Impl.ISA.X86.PopNumber
import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # The pop of a number for every stack on x86-64

  btcd's PopInt removes the top item with nipN and passes it to MakeScriptNum
  with the limit of four bytes. The module `PopNumber.lean` treats the case of
  an item of at most four bytes.

  Checked claims:
  * On an empty stack the run returns an error, and the stack stays empty.
  * Otherwise the run removes the top item. It returns the number of the item
    if the item has at most four bytes, and an error if it is longer.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked code behind PopInt, and the contracts of the runtime. The
allocator gets `d` bytes of the stack. -/
structure PopCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The removal of an item. -/
  stack : StackNeeds p lib H d I start
  /-- The code of PopInt. -/
  pop : Linked p I start (btcdAMD64StackPopIntBase, btcdAMD64StackPopInt)
  /-- The number parser. -/
  number : Linked p I start (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)

/-- What the parser needs. -/
theorem PopCode.parser {p : Permissions} {lib : Library} {H : GoHeap} {d : Nat} {I : Word → Prop}
    {start : Memory} (h : PopCode p lib H d I start) : NumberRead.Needs p lib H d I start :=
  ⟨h.number, h.stack.slices.user, h.stack.box, h.stack.boxes, h.stack.type⟩

/-- The stack object at `stk` does not ask for minimal numbers. The byte is an
input. -/
def Lax (p : Permissions) (I : Word → Prop) (start : Memory) (stk : Word) : Prop :=
  Span p.readable (stk + 24) 1 ∧ Span I (stk + 24) 1 ∧ readLE start (stk + 24) 1 = 0

/-- PopInt at its return, for a stack with the items at its entry. -/
def PopOutcome (stk main : Word) (slots : Nat) (t : State) : List Item → Prop
  | [] => t.regs 3 ≠ 0
  | x :: rest => Parsed 4 x.bytes (t.regs 0) (t.regs 3) ∧ Holds t.mem stk main slots rest

namespace PopNumber

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth d slots cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {xs : List Item}
  {l : Segwit.Fields}

/-- The routine returns the error of nipN. -/
theorem fails (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (48, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64StackPopInt))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 27) sp g s)
    (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 3 = s.regs 7 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) mem
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_right (by simpa using bad)]
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- PopInt removes and reads the top item of any stack. -/
theorem pop_run (enter : GoEnter p H depth 16 here btcdAMD64StackPopInt I start s)
    (needs : PopCode p lib H d I start) (deep : 200 + d ≤ depth ∧ 264 ≤ depth)
    (at_ : s.regs 0 = stk) (lax : Lax p I start stk)
    (owned : Owned p H ⟨s.regs 4, depth, 16⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ PopOutcome stk main slots t xs ∧
      GoEffect p writerAssert H (s.regs 4) (ranges stk main slots ++ [(s.regs 4 + 8, 8)])
        (H.charge 24) s.mem t.mem) s := by
  have user := needs.stack.slices.user
  have code := needs.pop
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 48) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide) owned holds
  refine .block (ask b.stage.kept code user (by omega) run at_) fun u ⟨m, k, at1, u0, u3⟩ => ?_
  have b1 := b.turn k
  refine b1.nip at1 needs.stack (by omega) (by decide) u0 (i := 0) (by rw [u3]; decide) (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped b2 => ?_)
    fun t eq run fault b2 => ?_
  · obtain rfl := StackMoves.nip_top eq
    have item := seen x (.head _)
    have k2 := b2.stage.kept
    refine .block (submit k2 code user (by omega) run popped.fine.1
      ⟨user.read lax.1, (k2.frame.read lax.2.1).trans lax.2.2⟩)
      fun v ⟨at2, v0, v3, v6, v7⟩ => ?_
    have enter2 := at2.enter k2.frame needs.number (d := depth - 56) (slots := 48) (by omega)
      (by decide) (by decide)
    have pointer : v.regs 0 = x.ptr := v0.trans popped.ptr
    have source := Source.input enter2.frame (item.1.mono fun _ h => h.1)
      (item.1.mono fun _ h => h.2)
    refine (makeNumber_run (limit := 4) (bytes := x.bytes) enter2 needs.parser (by omega)
      (by rw [pointer]; exact source)
      (fun i hi => ?_) (v3.trans popped.size) (by have := item.2.2.1; omega) v6 (by decide)
      (by rw [v7]; decide) ?_).bind fun w ⟨back, parsed, e⟩ => ?_
    · rw [pointer, enter2.frame.same _ (item.1.2 i hi).2]
      exact item.2.1 i hi
    · have := (at2.hidden k2.frame (by omega)).grown.room
      have := b2.stage.effect.grown.room
      omega
    have b3 := b2.calm at2 (by omega) e (by simp [Segwit.Avoid, Layout.top]) (by decide)
    refine Served.block (leave (b3.stage.forget (l' := [(48, 8, readLE s.mem (s.regs 4) 8)])
      (List.forall_mem_singleton.mpr (.tail _ (.head _)))).kept code user enter.canonical
        (at2.back back)) fun y ⟨run, mem, y0, y3⟩ => .done ?_
    have ⟨back, e⟩ := close (mem ▸ b3.stage) run
    exact ⟨back, ⟨by rw [y0, y3]; exact parsed, mem ▸ b3.holds⟩, by simpa using e⟩
  obtain rfl := StackMoves.nip_empty eq
  refine .block (fails b2.stage.kept (by simp) code user enter.canonical run fault.ne_nil)
    fun y ⟨run, mem, y3⟩ => .done ?_
  have ⟨back, e⟩ := close (mem ▸ b2.stage) run
  exact ⟨back, by rw [PopOutcome, y3]; exact fault.ne_nil, by simpa using e⟩

end PopNumber

end BtcLean.Impl.ISA.X86
