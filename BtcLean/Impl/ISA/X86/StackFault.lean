import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # A stack method that builds its own error on x86-64

  DupN, OverN and abstractVerify build a script error in their frame and convert
  it, as nipN does.

  Checked claims:
  * The runtime returns a new script error for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main base ret link : Word} {depth d slots cost n : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {xs : List Item} {code : Array (BitVec 8)}
  {r : Option (List Item)} {s u : State} {post : State → Prop}

/-- The method built an error at the offset `off` of its frame and calls the
runtime to convert it. -/
theorem Stage.fault {off F : Nat} {ptr : Word}
    (b : Stage p H L rs sp g depth I start first
      [(off + 16, 8, word 31), (off + 8, 8, ptr), (off, 8, word 28), (F, 8, link)] cost m)
    (at_ : Enters btcdAMD64ConvTBase ret sp g m u) (needs : StackNeeds p lib H d I start)
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (type : u.regs 0 = btcdAMD64ScriptErrorTypeBase) (place : u.regs 3 = sp + word off)
    (inside : 16 ≤ off ∧ off + 24 ≤ F ∧ F + 8 ≤ L.top) (fits : 16 ≤ L.frame)
    (room : cost + H.charge 24 ≤ H.room first)
    (next : ∀ t, Runs ret sp g t → StackFault p H btcdAMD64ErrorITabBase (t.regs 0) first t.mem →
      Stage p H L rs sp g depth I start first [(F, 8, link)] (cost + H.charge 24) t.mem →
      Served p lib post t) : Served p lib post u := by
  have at_off (j : Nat) : sp + word off + word j = sp + word (off + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have hold {q : Nat × Nat × Word} (mem : q ∈ [(off + 16, 8, word 31), (off + 8, 8, ptr),
      (off, 8, word 28), (F, 8, link)]) := b.kept.holds q mem
  have avoid : Avoid [(off + 16, 8, word 31), (off + 8, 8, ptr), (off, 8, word 28), (F, 8, link)]
      [(0, 16)] L.top := by
    simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  refine b.kept.box needs.boxes at_ needs.box deep canonical needs.type type place inside.1
    (by omega) ⟨hold (.tail _ (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 8)).trans (hold (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 16)).trans (hold (.head _))⟩ ?_ avoid fits
    fun t run k new => next t run ⟨rfl, _, _, new.before b.effect.grown⟩ ?_
  · have := b.effect.grown.room
    omega
  simpa using (b.turn k).forget (l' := [(F, 8, link)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .tail _ (.tail _ (.tail _ (.head _)))

end BtcLean.Impl.ISA.X86
