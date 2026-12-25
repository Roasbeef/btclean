import BtcLean.Impl.ISA.X86.NumberCalls
import BtcLean.Impl.ISA.X86.NumericCode
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackOutcome

/-!
  # The numeric opcodes on x86-64 from entry to return

  A numeric opcode pops its numbers one after the other. The proof follows the
  pops by induction, so it is the same for one, two and three numbers and for
  every function of them.

  Checked claims:
  * If the code between the calls is right, then the function returns nil and
    the stack of the Script rule, or an error exactly when the rule fails.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job Visit)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (StackRuns opcodeArgs)
open BtcLean.Script BtcLean.Script.Interpreter

/-- The linked code behind the pops and the push. The allocator gets `d` bytes
of the stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The pops. -/
  pop : PopCode p lib H d I start
  /-- The push. -/
  push : PushCode p lib H d I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start first m : Memory}
  {base sp g stk main link : Word} {rs : List (Word × Nat)} {n d depth size cost : Nat}
  {value : List Int → Int} {exits : List Nat} {got : List Int} {xs : List Item}

/-- The rest of a numeric opcode from the call of a pop, when `rem` more pops
follow this one. -/
theorem pops_run (code : Code p H I start base n value exits) (needs : Needs p lib H d I start)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (lax : Lax p I start stk) (rem : Nat) {got : List Int} {xs : List Item} {cost : Nat}
    {m : Memory} {s : State} (count : got.length + rem + 1 = n)
    (at_ : Enters btcdAMD64StackPopIntBase (base + word (37 + 20 * got.length)) sp g m s)
    (self : s.regs 0 = stk)
    (b : StackStage p H (layout n) rs sp g depth I start first stk main size
      (words n link stk got) cost xs m)
    (seen : ∀ x ∈ xs, x.At p I start) (small : ∀ i ∈ got, i.natAbs < 2 ^ 31)
    (room : cost + ((rem + 1) * H.charge 24 + H.charge 9) ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word (32 + 8 * n)) g t ∧
      Stage p H (layout n) rs sp g depth I start first []
        (cost + ((rem + 1) * H.charge 24 + H.charge 9)) t.mem ∧
      StackOutcome p H stk main size xs first t.mem (t.regs 0)
        (numbers value (rem + 1) got (xs.map Item.bytes))) s := by
  have split : (rem + 1) * H.charge 24 = rem * H.charge 24 + H.charge 24 := Nat.succ_mul ..
  rw [split] at room ⊢
  have less : got.length < n := by omega
  have home {got : List Int} : (24 + 8 * n, 8, link) ∈ words n link stk got :=
    List.mem_append_right _ (.tail _ (.head _))
  have fail {t : State} (run : Runs (base + word (37 + 20 * got.length)) sp g t)
      (bad : t.regs 3 ≠ 0)
      (b : Stage p H (layout n) rs sp g depth I start first (words n link stk got)
        (cost + H.charge 24) t.mem)
      (none : ∀ out, numbers value (rem + 1) got (xs.map Item.bytes) ≠ .ok out) :
      Served p lib (fun t => Runs link (sp + word (32 + 8 * n)) g t ∧
        Stage p H (layout n) rs sp g depth I start first []
          (cost + (rem * H.charge 24 + H.charge 24 + H.charge 9)) t.mem ∧
        StackOutcome p H stk main size xs first t.mem (t.regs 0)
          (numbers value (rem + 1) got (xs.map Item.bytes))) t := by
    refine .block (code.fail less b.kept home canonical run bad) fun u ⟨run, same, err⟩ =>
      .done ⟨run, by rw [same]; exact (b.forget (List.forall_mem_nil _)).weaken (by omega), ?_⟩
    cases eq : numbers value (rem + 1) got (xs.map Item.bytes) with
    | ok out => exact absurd eq (none out)
    | error e => exact fun zero => bad (err ▸ zero)
  refine b.popParsed at_ needs.pop deep (code.canonical.1 _ less) self lax seen (by omega)
    (words_avoid less (by omega)) (by dsimp only; omega) (fun t x ys eq run parsed b1 => ?_)
    fun t eq run bad b1 => fail run bad b1 fun out => by simp [eq, numbers]
  subst eq
  unfold Parsed at parsed
  cases eq : ScriptNum.read false 4 x.bytes with
  | none =>
    rw [eq] at parsed
    exact fail run parsed b1.stage fun out => by simp [numbers, readNumber, eq]
  | some v =>
  rw [eq] at parsed
  obtain ⟨top, fine⟩ := parsed
  have read : readNumber x.bytes = .ok v := by simp [readNumber, eq]
  have rule : numbers value (rem + 1) got ((x :: ys).map Item.bytes) =
      numbers value rem (got ++ [v]) (ys.map Item.bytes) := by
    simp [numbers, read]
  rw [rule]
  have small1 : ∀ i ∈ got ++ [v], i.natAbs < 2 ^ 31 := by
    intro i mem
    rcases List.mem_append.mp mem with mem | mem
    · exact small i mem
    rw [List.mem_singleton.mp mem]
    exact read_small read
  have old : ∀ y ∈ ys, y ∈ x :: ys := fun y mem => .tail _ mem
  cases rem with
  | succ rem =>
    have step := code.more (v := v) (by omega) b1.stage.kept (by omega) run fine top
    refine .block step fun u ⟨q, k, at2, self2⟩ => ?_
    refine (pops_run code needs deep canonical lax rem (got := got ++ [v])
      (by rw [List.length_append, List.length_singleton]; omega)
      (by rw [List.length_append, List.length_singleton]; exact at2) self2 (b1.turn k)
      (fun y mem => seen y (old y mem)) small1 (by omega)).mono fun t ⟨run, stage, out⟩ =>
        ⟨run, stage.weaken (by omega), out.wider old⟩
  | zero =>
    refine .block (code.push (by omega) b1.stage.kept (by omega) small1 run fine top)
      fun u ⟨e, exit, q, k, at2, self2, arg⟩ => ?_
    have total : (got ++ [v]).length = n := by
      rw [List.length_append, List.length_singleton]
      omega
    have free : ys.length < size := by
      have := b.holds.room
      rw [List.length_cons] at this
      omega
    refine (b1.turn k).pushEncoding at2 needs.push (by omega) (code.canonical.2 e exit) self2 arg
      (code.small _ total small1) free (by omega) (words_avoid less (by omega))
      (by dsimp only; omega) fun t y bytes run new b3 => ?_
    refine .block (code.done exit b3.stage.kept home canonical run) fun w ⟨run, same, zero⟩ =>
      .done ⟨run,
        by rw [same]; exact (b3.stage.forget (List.forall_mem_nil _)).weaken (by omega),
        zero, y, ys, by rw [bytes], by rw [same]; exact new, by rw [same]; exact b3.holds, old⟩
termination_by rem

/-- A numeric opcode does what its rule on the main stack says. -/
theorem numbers_run {j : Job} {lib : Library} {op : UInt8} {img : Array (BitVec 8)}
    {rule : List (List UInt8) → Except ScriptError (List (List UInt8))}
    (code : ∀ v m, Given j v m → Canonical j.p → Linked j.p v.I m (base, img) →
      Code j.p j.H v.I m base n value exits)
    (known : ∀ v m, Given j v m → Linked j.p v.I m (base, img) ∧ Needs j.p lib j.H d v.I m)
    (some' : 1 ≤ n) (few : n ≤ 3) (same : ∀ stack, Same (numbers value n [] stack) (rule stack))
    (fee : n * j.H.charge 24 + j.H.charge 9 ≤ j.fee)
    (deep : 256 + d ≤ j.need ∧ 320 ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => rule := by
  rintro v s rfl e
  obtain ⟨text, needs⟩ := known v s.mem e.given
  have ready := code v s.mem e.given e.user text
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have g := e.given.stage
  obtain ⟨sp, at_, run, b, close⟩ := StackStage.place (L := layout n) (d := j.need - (24 + 8 * n))
    o.enter (by dsimp only; omega) (by dsimp only; omega) o.owned o.holds
  have lax : Lax j.p v.I s.mem (j.pl.vm + 288) := by
    have eq : j.pl.vm + 288 + 24 = j.pl.vm + 312 := by rw [BitVec.add_assoc]; rfl
    rw [Lax, eq]
    refine ⟨g.read.field 312 1 (by decide), ?_, g.header.2.2⟩
    have own := g.fixed.2.field 8 1 (by decide)
    rwa [BitVec.add_assoc] at own
  have nil : RV64.Span j.p.readable j.pl.vm 1 := by
    have := g.read.field 0 1 (by decide)
    rwa [BitVec.add_zero] at this
  refine .block (ready.opens b.stage.kept (by omega) run e.args.2.2.2.2
    (e.user.read nil)) fun u ⟨m, k, at1, self⟩ => ?_
  have split : (n - 1 + 1) * j.H.charge 24 = n * j.H.charge 24 := by rw [Nat.sub_add_cancel some']
  have room := o.room
  refine (pops_run ready needs (by omega) o.enter.canonical lax (n - 1) (got := [])
    (by rw [List.length_nil]; omega) (by simpa using at1) self (b.turn k) o.stack.2.2.2 nofun
    (by omega)).mono fun t ⟨run, stage, out⟩ => ?_
  have ⟨back, effect⟩ := close stage (by
    rwa [show 32 + 8 * n = (layout n).frame + 8 by dsimp only; omega] at run)
  rw [Nat.sub_add_cancel some'] at out effect
  simp only [Nat.zero_add] at effect
  refine ⟨back, ?_⟩
  rw [o.bytes]
  refine (out.same (same _)).after e.given o.stack (n := 40) le_rfl (by omega) ?_
  rw [← e.run.stack]
  exact ⟨effect.grown, effect.kept⟩

end BtcLean.Impl.ISA.X86.Numeric
