import BtcLean.Impl.ISA.LoopShuffle
import BtcLean.Impl.ISA.X86.LoopNipTuck
import BtcLean.Impl.ISA.X86.StackCode
import BtcLean.Impl.ISA.X86.DropRun
import BtcLean.Impl.ISA.X86.DupRun
import BtcLean.Impl.ISA.X86.OverRun
import BtcLean.Impl.ISA.X86.RotRun
import BtcLean.Impl.ISA.X86.SwapRun
import BtcLean.Impl.ISA.X86.TuckRun

/-!
  # The stack methods in btcd's x86-64 script loop

  The dispatcher calls DropN, DupN, OverN, RotN and SwapN with a number for
  eleven opcodes. For OP_NIP it calls nipN and for OP_TUCK the method Tuck.

  Checked claims:
  * Each of these calls does what the Script rule says for its opcode, also on
    a stack that is too short.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (Items ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)
open BtcLean.Script.Interpreter (shuffle)

variable {j : Job} {lib : Library} {op : UInt8} {base : Word} {args : Args} {n top d : Nat}
  {image : Array (BitVec 8)}

/-- The number of a method in its argument register. -/
theorem low_count (n : Nat) : (word n).truncate 32 = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by simp [word])

/-- A method that returned with the items `r` or with an error. -/
theorem _root_.BtcLean.Impl.ISA.X86.MethodOutcome.shuffled {p : Permissions} {H : GoHeap}
    {sp vm main : Word} {m : Memory} {t : State} {r : Option (List Item)}
    (h : MethodOutcome p H sp (vm + 288) main 1003 n m t r) :
    Shuffled H sp vm main n (H.charge 24) m (t.regs 0) t.mem r := by
  cases r with
  | none => exact ⟨⟨h.2.grown, h.2.kept⟩, h.1.ne_nil⟩
  | some ys => exact
    ⟨GoSpent.wider ⟨h.2.2.2.grown, h.2.2.2.kept⟩ (fun _ mem => mem) (Nat.zero_le _), h.1, h.2.2.1⟩

/-- The dispatcher calls a method of the main stack. The proof of the method
gives the items `r items`. -/
theorem shuffle_leaves (err : (Nat → Word) → Word) (r : List Item → Option (List Item))
    (mem : op ∈ shuffles)
    (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (r items).map (List.map Item.bytes))
    (sub : ∀ items ys, r items = some ys → ∀ y ∈ ys, y ∈ items) (fits : 8 + n ≤ 48)
    (fee : j.H.charge 24 ≤ j.fee)
    (text : ∀ (v : Visit) m, j.extra v.I m → Linked j.p v.I m (base, image))
    (run : ∀ (v : Visit) (s : State) items, j.extra v.I s.mem → args j.pl.vm
        (Tokenizer.record TokenizerImages.btcdAMD64OpcodesBase op) v.data s.regs →
      GoEnter j.p j.H j.need (8 + n) base image v.I s.mem s → items.length ≤ 1000 →
      ScriptStack.Owned j.p j.H ⟨s.regs 4, j.need, 8 + n⟩ v.I (j.pl.vm + 288) j.pl.main 1003
        s.mem →
      ScriptStack.Holds s.mem (j.pl.vm + 288) j.pl.main 1003 items →
      j.H.charge 24 ≤ j.H.room s.mem →
      Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main n (j.H.charge 24)
        s.mem (err t.regs) t.mem (r items)) s) :
    Leaves j lib base args op err := by
  rintro v s rfl e
  have g := e.given
  obtain ⟨items, eq, st, few⟩ := g.items
  have fits' : 8 + n ≤ v.a.top := by have := g.area.2; omega
  refine (run v s items g.extra e.args
    ⟨by rw [e.run.stack, e.run.thread]; exact e.run, (text v _ g.extra).2.2,
      by rw [e.run.stack]; exact e.canonical, by
      rw [e.run.stack, e.run.thread]; exact g.frame.enter g.area.1 fits'⟩ few
    (by rw [e.run.stack]; exact g.stage.owned g.holds.engine.write g.area.1 fits') (g.stage.holds st)
    (fee.trans g.enough)).mono fun t ⟨back, out⟩ => ⟨back, (shuffle_rule _ mem).after g ?_⟩
  rw [e.run.stack] at out
  exact g.shuffled eq st (same items) (sub items) (by omega) fee out

section

variable (code : ∀ (v : Visit) m, j.extra v.I m → MethodCode j.p lib j.H d v.I m)
  (deep : 280 + d ≤ j.need ∧ 344 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee) (mem : op ∈ shuffles) (some' : 0 < n)
  (few : n ≤ 3)
include code deep fee mem some' few

/-- DropN for an opcode that removes `n` items. -/
theorem drop_runs (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (StackMoves.drops n items).map (List.map Item.bytes)) :
    Handles j lib btcdAMD64DropNBase (stackArgs n) op :=
  shuffle_leaves (n := 16) (· 0) (StackMoves.drops n) mem same (fun _ _ => StackMoves.drops_mem)
    (by decide) fee (fun v m x => (code v m x).drop) fun v s _ x a enter _ owned holds room =>
      (Drop.drop_run enter (code v _ x).drop (code v _ x).needs (by omega) a.1
        (by rw [a.2, low_count]) some' (by omega) owned holds room).mono
        fun _ h => ⟨h.1, h.2.shuffled⟩

/-- DupN for an opcode that copies the top `n` items. -/
theorem dup_runs (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (StackMoves.copies (n - 1) n items).map (List.map Item.bytes)) :
    Handles j lib btcdAMD64DupNBase (stackArgs n) op :=
  shuffle_leaves (n := 16) (· 0) (StackMoves.copies (n - 1) n) mem same
    (fun _ _ => StackMoves.copies_mem) (by decide) fee (fun v m x => (code v m x).dup)
    fun v s _ x a enter few' owned holds room =>
      (Dup.dup_run enter (code v _ x).dup (code v _ x).needs (by omega) a.1
        (by rw [a.2, low_count]) some' owned holds (by omega) room).mono
        fun _ h => ⟨h.1, h.2.shuffled⟩

/-- OverN for an opcode that copies the `n` items below the top `n`. -/
theorem over_runs (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (StackMoves.copies (2 * n - 1) n items).map (List.map Item.bytes)) :
    Handles j lib btcdAMD64OverNBase (stackArgs n) op :=
  shuffle_leaves (n := 16) (· 0) (StackMoves.copies (2 * n - 1) n) mem same
    (fun _ _ => StackMoves.copies_mem) (by decide) fee (fun v m x => (code v m x).over)
    fun v s _ x a enter few' owned holds room =>
      (Over.over_run enter (code v _ x).over (code v _ x).needs (by omega) a.1
        (by rw [a.2, low_count]) some' (by omega) owned holds (by omega) room).mono
        fun _ h => ⟨h.1, h.2.shuffled⟩

/-- RotN for an opcode that moves the third group of `n` items to the top. -/
theorem rot_runs (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (StackMoves.moves (3 * n - 1 : Nat) n items).map (List.map Item.bytes)) :
    Handles j lib btcdAMD64RotNBase (stackArgs n) op :=
  shuffle_leaves (n := 16) (· 0) (StackMoves.moves (3 * n - 1 : Nat) n) mem same
    (fun _ _ => StackMoves.moves_mem) (by decide) fee (fun v m x => (code v m x).rot)
    fun v s _ x a enter few' owned holds room =>
      (Rot.rot_run enter (code v _ x).rot (code v _ x).needs (by omega) a.1
        (by rw [a.2, low_count]) some' (by omega) owned holds room).mono
        fun _ h => ⟨h.1, h.2.shuffled⟩

/-- SwapN for an opcode that swaps the top two groups of `n` items. -/
theorem swap_runs (same : ∀ items, shuffle (Opcode.ofByte op) (items.map Item.bytes) =
      (StackMoves.moves (2 * n - 1 : Nat) n items).map (List.map Item.bytes)) :
    Handles j lib btcdAMD64SwapNBase (stackArgs n) op :=
  shuffle_leaves (n := 16) (· 0) (StackMoves.moves (2 * n - 1 : Nat) n) mem same
    (fun _ _ => StackMoves.moves_mem) (by decide) fee (fun v m x => (code v m x).swap)
    fun v s _ x a enter few' owned holds room =>
      (Swap.swap_run enter (code v _ x).swap (code v _ x).needs (by omega) a.1
        (by rw [a.2, low_count]) some' (by omega) owned holds room).mono
        fun _ h => ⟨h.1, h.2.shuffled⟩

end

/-- The five methods with a number do what the rules of their eleven opcodes
say. -/
theorem methods_run (code : ∀ (v : Visit) m, j.extra v.I m → MethodCode j.p lib j.H d v.I m)
    (deep : 280 + d ≤ j.need ∧ 344 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee) (op : UInt8) (n off : Nat) (fn : Word)
    (site : (op.toNat, n, off, fn) ∈ stackSites) : Handles j lib fn (stackArgs n) op := by
  have rules := StackMoves.shuffle_methods Item.bytes
  simp only [stackSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  have at_ {k : Nat} (eq : op.toNat = k) : op = UInt8.ofNat k := by rw [← eq, UInt8.ofNat_toNat]
  rcases site with ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ |
    ⟨eq, rfl, -, rfl⟩ <;>
    obtain rfl := at_ eq
  · exact drop_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).1
  · exact dup_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.1
  · exact dup_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.1
  · exact over_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.2.1
  · exact rot_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.2.2.2.1
  · exact swap_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.2.2.2.2.2.1
  · exact drop_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.1
  · exact dup_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.1
  · exact over_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.1
  · exact rot_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.2.2.1
  · exact swap_runs code deep fee (by decide) (by decide) (by decide) fun _ =>
      (rules _).2.2.2.2.2.2.2.2.2.1

/-- nipN with the index one does what the rule of OP_NIP says. -/
theorem nip_runs (code : ∀ (v : Visit) m, j.extra v.I m → MethodCode j.p lib j.H d v.I m)
    (deep : 144 + d ≤ j.need ∧ 208 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee) :
    Leaves j lib btcdAMD64NipNBase (stackArgs 1) 119 (· 7) := by
  refine shuffle_leaves (n := 16) (· 7) (fun items => (StackMoves.nip 1 items).map (·.2))
    (by decide) (fun items => ?_) (fun items ys eq => ?_) (by decide) fee
    (fun v m x => (code v m x).needs.nip) fun v s items x a enter _ owned holds room =>
      (Nip.nip_run (i := 1) enter (code v _ x).needs deep a.1 (by rw [a.2]; decide) owned holds
        room).mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
  · refine ((StackMoves.shuffle_methods Item.bytes items).2.2.2.2.2.2.2.2.2.2.2.1).trans ?_
    rw [Option.map_map]; rfl
  · obtain ⟨⟨y, zs⟩, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact (StackMoves.nip_mem at_).2
  cases eq : StackMoves.nip 1 items with
  | none =>
    rw [eq] at out
    exact ⟨GoSpent.wider ⟨out.2.grown, out.2.kept⟩
      (fun _ mem => List.mem_append_right _ mem) le_rfl, out.1.ne_nil⟩
  | some r =>
    rw [eq] at out
    exact ⟨GoSpent.wider ⟨out.2.2.grown, out.2.2.kept⟩
      (fun _ mem => mem) (Nat.zero_le _), out.1.fine.1, out.2.1⟩

/-- Tuck does what the rule of OP_TUCK says. -/
theorem tuck_runs (code : ∀ (v : Visit) m, j.extra v.I m → MethodCode j.p lib j.H d v.I m)
    (deep : 272 + d ≤ j.need ∧ 336 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee) :
    Handles j lib btcdAMD64TuckBase tuckArgs 125 :=
  shuffle_leaves (n := 8) (· 0) StackMoves.tuck (by decide)
    (fun items => (StackMoves.shuffle_methods Item.bytes items).2.2.2.2.2.2.2.2.2.2.2.2)
    (fun _ _ => StackMoves.tuck_mem) (by decide) fee (fun v m x => (code v m x).tuck)
    fun v s _ x a enter few owned holds room =>
      (Tuck.tuck_run enter (code v _ x).tuck (code v _ x).needs deep a owned holds (by omega)
        room).mono fun _ h => ⟨h.1, h.2.shuffled⟩

end BtcLean.Impl.ISA.X86.Loop
