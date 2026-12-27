import BtcLean.Impl.ISA.LoopRestored
import BtcLean.Impl.ISA.RV64.LoopLeaves
import BtcLean.Impl.ISA.RV64.LoopRefill

/-!
  # Step starts the redeem script on RV64

  The engine has the longer list and the restored stack. In its last part Step
  installs the redeem script, or it reports the end if this script is empty.

  Checked claims:
  * If the redeem script is empty, then the engine is done, and the main stack
    holds the saved items below it.
  * Else the loop calls Step for the first opcode of the redeem script on these
    items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

section

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm o b : Word} {I : Word → Prop}
  {m : Memory} {n k : Nat}

/-- Bytes outside of the stack that no runtime call changes can become inputs. -/
theorem Frames.join {J : Word → Prop} (h : Frames p H a g I vm m)
    (off : ∀ x, J x → a.Off x ∧ H.Safe a.sp m x) : Frames p H a g (fun x => I x ∨ J x) vm m :=
  { h with
    frame := h.frame.protect (fun x new => (off x new).1) fun x new => (off x new).2
    step := ⟨h.step.1, h.step.2.1.mono fun _ => .inl, h.step.2.2⟩
    barrier := ⟨h.barrier.1, h.barrier.2.1.mono fun _ => .inl, h.barrier.2.2⟩ }

/-- A new object of the loop becomes an input. -/
theorem Frames.protect (h : Frames p H a g I vm m) (own : GoOwned p H a I o n m) :
    Frames p H a g (fun x => I x ∨ Hits (o, n) x) vm m :=
  h.join fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact ⟨own.off.2 i lt, own.safe.2 i lt⟩

/-- An older object is apart from the new input. -/
theorem owned_protect {old : Memory} (h : GoOwned p H a I b k m) (was : GoOwned p H a I b k old)
    (free : ∀ i < n, ¬H.live old (o + word i)) :
    GoOwned p H a (fun x => I x ∨ Hits (o, n) x) b k m :=
  { h with
    apart := fun x mem => mem.elim (h.apart x) fun hit => by
      by_contra! inside
      obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (b, k)) inside
      exact absurd hit (Nat.not_lt.mpr (was.miss free i lt)) }

end

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back q arr : Word}
  {x : Item} {rest items its : List Item} {cost more : Nat} {S : Scripts}

/-- The last part of Step keeps the main stack. -/
theorem Passing.main_kept {n : Nat} {rs : List (Word × Nat)}
    (M : Passing j w back link n rs cost m heap)
    (s : GoSpent j.H w.a.sp (lastWords j.pl.vm) more heap out)
    (st : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows its) :
    Stacked j.p w.I out (j.pl.vm + 296) j.pl.main j.pl.rows its := by
  have fits := M.ready.holds.engine.read.1
  have at_ (i : Nat) (lt : i < 8) :
      i < (cells j.pl w.conds w.room (j.under 256).ctx.sigVersion).length := by
    simp [cells, openWords]
    omega
  have still {r : Word × Nat} (mem : r ∈ stillWords j.pl.vm) :=
    (M.ready.holds.clear r mem _ (List.getElem_mem (at_ 5 (by decide)))).symm
  have kept (q : Word × Nat) (own : GoOwned j.p j.H w.a w.I q.1 q.2 m)
      (away : ∀ r ∈ lastWords j.pl.vm, Apart q r) : ∀ x, Hits q x → out x = heap x := by
    intro x hit
    obtain ⟨o, lt, rfl⟩ := hit.offset
    refine s.kept _ ((own.after M.spent.grown).safe.2 o lt) fun r one => ?_
    by_contra! inside
    exact away r one _ hit inside
  have rows := kept (j.pl.main, 24 * j.pl.rows) (M.ready.late_own _ (.tail _ (.tail _ (.head _))))
    fun r mem => by
      simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · refine (still (r := (j.pl.vm + 128, 40)) (.head _)).mono_right ?_
        have := Part.at_ (s := (j.pl.vm + 128, 40)) 24 8 (show 24 + 8 ≤ 40 by decide)
        rwa [BitVec.add_assoc] at this
      · exact M.ready.holds.cell_apart (at_ 5 (by decide)) (at_ 0 (by decide)) (by decide)
      · exact (still (r := (j.pl.vm + 176, 112)) (.tail _ (.head _))).mono_right
          (Part.head (by decide))
  have count := kept (j.pl.vm + 296, 8) (M.ready.late_own _ (.tail _ (.head _))) fun r mem => by
    simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact field_apart fits 296 8 152 8 (by decide) (by decide)
    · exact field_apart fits 296 8 168 8 (by decide) (by decide)
    · exact field_apart fits 296 8 176 88 (by decide) (by decide)
  refine stacked_kept st (fun y mem => ⟨mem, s.kept y (M.frames.frame.safe y mem) fun r one =>
    (M.ready.last_own r one).apart y mem⟩)
    (read_first count (M.ready.holds.engine.read.field 296 8 (by decide)).1 le_rfl) rows
    (M.ready.holds.cell_fits (at_ 5 (by decide)))

end BtcLean.Impl.ISA.RV64.Loop
