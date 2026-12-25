import BtcLean.Impl.ISA.RV64.BuildWitnessNestedPush
import BtcLean.Impl.ISA.RV64.BuildWitnessNestedStore

/-!
# btcd's buildWitnessProgram finds a witness program inside P2SH on RV64

The input script is one direct push of the redeem script, and the redeem script is a
witness program.

Checked claim:

* `returns_nested`: the function calls the runtime three times and returns a nil error. It
  stores the version and the program in the engine. It keeps all protected bytes outside
  its stack area.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.FinalToken (last place_one)

set_option maxRecDepth 32768

variable {p : Permissions} {R : Word → Prop} {respond : State → Option State} {sp : Word}
  {bytes sig program : List UInt8} {ver : Nat} {s : State}

/-- For a P2SH input whose input script is the direct push of a witness program,
`buildWitnessProgram` stores the program in the engine and returns a nil error. -/
theorem returns_nested (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = sp + 88)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = s.regs 17 &&& 1) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (found : Script.witnessProgram? (last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (last sig).data.length :: (last sig).data)
    (code : Methods p s.mem)
    (access : RedeemAccess p s.mem sp (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (nested : NestedCode p R sp s.mem) (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest sp) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead sp 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec)
    (given : Span R (s.regs 11) sig.length) (barrier : Span R btcdRV64Barrier 4)
    (object : Span p.writable (s.regs 10) 440) (lined' : (s.regs 10).toNat % 8 = 0)
    (apart : DisjointRead (s.regs 10) 440 sp 153)
    (away : DisjointRead (s.regs 10) 440 btcdRV64BuildWitnessProgramBase
      btcdRV64BuildWitnessProgram.size)
    (clear : DisjointRead (s.regs 10) 440 btcdRV64Barrier 4)
    (runtime : CanonicalPush.Runtime p (helperLive R sp) respond (pushFrame sp) (s.regs 27)
      (s.regs 11 + 1) (last sig).data.length s) :
    ∃ t, CanonicalPush.Via p respond (pushFrame sp) (s.regs 27) (s.regs 11 + 1)
        (last sig).data.length s t ∧
      t.pc = s.regs 1 ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = s.regs 27 ∧ t.regs 10 = 0 ∧
      t.regs 11 = 0 ∧ ∃ (c : Word) (mid : Memory),
        (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
        Preserved R (lowest sp) 505 s.mem mid ∧
        readLE mid (sp + 88) 8 = readLE s.mem (sp + 88) 8 ∧
        t.mem = stored mid (s.regs 10) (word ver) (s.regs 11 + 3) (word program.length) c := by
  have few := Program.size found
  have total : sig.length = (last sig).data.length + 1 := by
    have := congrArg List.length single
    simpa using this
  have some' : sig ≠ [] := by
    rintro rfl
    simp at total
  obtain ⟨t, k, c, ⟨inside, place⟩, ⟨bounds, limit⟩, via, pc₄, top₄, g₄, count, nil, room, copy,
      kept', link, kept, held⟩ :=
    pushes_nested pc stack size len witness bound hash pushes some' rfl found code access nested
      marker safe marked script outside contents given (fun k inside place => by
        obtain rfl := place_one found single inside place
        exact runtime)
  obtain rfl := place_one found single inside place
  have own {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 505 a n) :
      DisjointRead sp 153 a n := by
    have := gap.storeField 352 153 (by decide)
    rwa [show lowest sp + BitVec.ofNat 64 352 = sp from (lowest_at sp).1] at this
  rw [← total] at count room
  -- the comparison and the stores
  obtain ⟨before, out, rest, dec, step, pc₅, top₅, g₅, zero, zero', mid, only, link', mem⟩ :=
    nested_store (sig := sig) (redeem := (last sig).data) (c := c) (bit := s.regs 17) pc₄ top₄ nil
      count kept held single found (nested.after kept') (RedeemAccess.own access.read)
      (RedeemAccess.own access.write) (lined access.aligned) even access.script
      (own access.tables.1)
      (fun i lt => (kept'.byte given access.tables.1 lt).trans (access.contents i lt))
      room.1.2.1 (fun i lt => (copy i (by rw [← single]; exact lt)).trans (by
        congr 1
        exact (List.getElem_of_eq single lt).symm)) object lined' apart away access.barrier
      ((kept' _ _ barrier access.flag).trans access.disabled) clear (own access.flag)
  have shape : (last sig).data.length = program.length + 2 := by
    obtain ⟨op, item, eq⟩ : ∃ op item, (last sig).data = op :: item :: program := by
      generalize (last sig).data = redeem at found
      match redeem with
      | [] | [_] => simp [Script.witnessProgram?] at found
      | op :: item :: rest =>
        rw [Script.witnessProgram?] at found
        split at found
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj found)
          exact ⟨op, item, rfl⟩
        · contradiction
    rw [eq]
    rfl
  refine ⟨out, via.append (rest.tail step), pc₅, top₅, g₅.trans g₄, zero, zero', c + -2, mid, ?_,
    kept'.trans (of_framed ?_), link'.trans link, mem⟩
  · have less : (c + -2).toNat = (2 ^ 64 - 2 + c.toNat) % 2 ^ 64 := by
      rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub]
      rfl
    omega
  · intro a n gap
    exact only a n (own gap)

end BtcLean.Impl.ISA.RV64.BuildWitness
