import BtcLean.Impl.ISA.X86.OpCheckSigPops
import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # btcd's x86-64 opcodeCheckSig on a stack without two items

  The opcode removes the public key and then the signature. Each removal may
  fail, and the opcode returns the error of the removal.

  Checked claims:
  * With fewer than two items on the stack the opcode returns an error.
  * It changes only its argument slots, the main stack and the heap.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main : Word}
  {depth d slots cost k : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {xs : List Item} {l : Segwit.Fields}

/-- The opcode returns the error of a removal. -/
theorem popFailed (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (1056, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (place : k = 61 ∨ k = 113)
    (run : Runs (here + word k) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 1064) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 1056#64) 8 = link := h.holds (1056, 8, link) mem
  rcases place with rfl | rfl
  all_goals
    refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 1048 8 (by decide), h.get user 1056 8 (by decide), canonical,
      rfl, rfl, run.thread, run.low, run.high⟩

/-- With fewer than two items on the stack opcodeCheckSig returns an error. -/
theorem short_run (enter : GoEnter p H depth 48 here btcdAMD64OpcodeCheckSig I start s)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (needs : StackNeeds p lib H d I start)
    (deep : 1208 + d ≤ depth ∧ 1272 ≤ depth)
    (at_ : s.regs 6 = vm) (engine : UserSpan p.readable vm 1)
    (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) main slots s.mem)
    (holds : Holds s.mem (vm + 288) main slots xs) (few : xs.length < 2)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 ≠ 0 ∧
      GoEffect p writerAssert H (s.regs 4) (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 40)])
        (H.charge 24) s.mem t.mem) s := by
  have user := needs.slices.user
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 1056) enter
    (show 1056 + (depth - 1056) ≤ depth by omega) (by decide) owned holds
  -- An error of a removal ends the opcode.
  have fails {l : Segwit.Fields} {k : Nat} {ys : List Item} {t : State}
      (place : k = 61 ∨ k = 113) (mem : (1056, 8, readLE s.mem (s.regs 4) 8) ∈ l)
      (run : Runs (here + word k) (s.regs 4 - word 1056) (s.regs 14) t)
      (fault : StackFault p H (t.regs 7) (t.regs 6) s.mem t.mem)
      (b : StackStage p H layout (ranges (vm + 288) main slots) (s.regs 4 - word 1056) (s.regs 14)
        (depth - 1056) I start s.mem (vm + 288) main slots l (H.charge 24) ys t.mem) :
      Served p lib (fun t => Back s t ∧ t.regs 0 ≠ 0 ∧ GoEffect p writerAssert H (s.regs 4)
        (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 40)]) (H.charge 24) s.mem t.mem) t :=
    .block (popFailed b.stage.kept mem code user enter.canonical place run fault.ne_nil)
      fun y ⟨run, mem, y0⟩ =>
        have ⟨back, e⟩ := close (mem ▸ b.stage) run
        .done ⟨back, by rw [y0]; exact fault.ne_nil, e⟩
  refine .block (OpCheckSig.enter (q := ⟨0, 0, 0, 0, vm⟩) b.stage.kept code user (by omega) run at_
    engine) fun u ⟨m, k, at1, u0, u3⟩ => ?_
  have b1 := b.turn k
  refine b1.nip at1 needs (by omega) (by decide) u0 (i := 0) (by rw [u3]; decide) (by omega)
    (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped b2 => ?_)
    fun t eq run fault b2 => ?_
  · obtain rfl := StackMoves.nip_top eq
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using few)
    refine .block (OpCheckSig.next (q := ⟨x.ptr, word x.cap, 0, 0, vm⟩) (key := x.bytes)
      b2.stage.kept code user (by omega) run popped.ptr popped.size popped.room popped.fine.1)
      fun v ⟨m', k', at2, v0, v3⟩ => ?_
    have b3 := b2.turn k'
    refine b3.nip at2 needs (by omega) (by decide) v0 (i := 0) (by rw [v3]; decide) (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq _ _ _ => ?_)
      fun t eq run fault b4 => ?_
    · simp [StackMoves.nip] at eq
    exact fails (.inr rfl) (.head _) run fault (by simpa only [Nat.zero_add] using b4)
  exact fails (.inl rfl) (.tail _ (.tail _ (.head _))) run fault
    (by simpa only [Nat.zero_add] using b2)

end BtcLean.Impl.ISA.X86.OpCheckSig
