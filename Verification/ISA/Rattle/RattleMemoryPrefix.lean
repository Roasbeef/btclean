import RattleEffects
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Alignment through the first return

  A trace that passes the first RET can enter arbitrary caller code.
  Restrict prefixes to instructions before that RET. Each additional
  step comes from the ordinary linked decoder. The generic block rule
  checks its operand alignment and the first stack target.

  Checked claims:
  * Every fetched instruction through the first return is aligned and call-free.
  * Decoded blocks preserve the prefix obligations through their successors.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 220000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- One successful decoded step that has not retired a return. -/
def NonReturn (s t : State) : Prop :=
  ∃ op n, firstDecode (parcels s.mem s.pc) 15 = some (op, n) ∧ op ≠ .ret ∧ execute op n s = some t

/-- Every fetched instruction up to and including the first RET meets
the data alignment requirement for its operands. -/
def AlignedUntilRet (s : State) : Prop :=
  ∀ t, Relation.ReflTransGen NonReturn s t → ∀ op n,
    firstDecode (parcels t.mem t.pc) 15 = some (op, n) → Aligned op n t

/-- Every first RET reads the supplied target from its current stack. -/
def FirstReturn (s : State) (target : Word) : Prop :=
  ∀ t, Relation.ReflTransGen NonReturn s t → ∀ n,
    firstDecode (parcels t.mem t.pc) 15 = some (.ret, n) → readLE t.mem (t.regs 4) 8 = target

/-- This instruction is not a direct relative CALL. -/
def NonCall : Instruction → Prop
  | .call _ => False
  | _ => True

/-- No prefix before the first RET reaches a direct relative CALL. -/
def NoCallUntilRet (s : State) : Prop :=
  ∀ t, Relation.ReflTransGen NonReturn s t → ∀ d n,
    firstDecode (parcels t.mem t.pc) 15 ≠ some (.call d, n)

/-- Every reachable instruction through the first RET is aligned and
call-free, and the first RET reads the saved address. -/
def PrefixSafe (s : State) (target : Word) : Prop :=
  ∀ t, Relation.ReflTransGen NonReturn s t → ∀ op n,
    firstDecode (parcels t.mem t.pc) 15 = some (op, n) →
      Aligned op n t ∧ NonCall op ∧ (op = .ret → readLE t.mem (t.regs 4) 8 = target)

/-- A safe prefix provides both the alignment checks and the saved target. -/
theorem PrefixSafe.out {s : State} {target : Word} (h : PrefixSafe s target) :
    AlignedUntilRet s ∧ FirstReturn s target :=
  ⟨fun t path op n dec => (h t path op n dec).1,
   fun t path n dec => (h t path .ret n dec).2.2 rfl⟩

/-- A call-free prefix excludes a decoded CALL even when one is present
in the mapped instruction bytes outside that prefix. -/
theorem PrefixSafe.noCall {s : State} {target : Word} (h : PrefixSafe s target) :
    NoCallUntilRet s :=
  fun t path d n dec => (h t path (.call d) n dec).2.1

private theorem prepend {s : State} {op : Instruction} {n : Nat} {target : Word}
    (decoded : firstDecode (parcels s.mem s.pc) 15 = some (op, n)) (ok : Aligned op n s)
    (noncall : NonCall op) (back : op = .ret → readLE s.mem (s.regs 4) 8 = target)
    (tail : op ≠ .ret → ∀ u, execute op n s = some u → PrefixSafe u target) :
    PrefixSafe s target := by
  intro t path i k fetched
  rcases path.cases_head with eq | ⟨u, first, rest⟩
  · subst t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (decoded.symm.trans fetched))
    exact ⟨ok, noncall, back⟩
  obtain ⟨j, m, actual, nonret, step⟩ := first
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (decoded.symm.trans actual))
  exact tail nonret u step t rest i k fetched

/-- Alignment is checked before each operation. The current stack target
matters at RET. An interior step retains both fallthrough and the mapping. -/
def alignedPre (target : Word) (s : State) : Block → Prop
  | .ret => Aligned .ret 1 s ∧ readLE s.mem (s.regs 4) 8 = target
  | .exit op n => op ≠ .ret ∧ Aligned op n s ∧ NonCall op ∧
    requireStep (execute op n s) (fun t => PrefixSafe t target)
  | .next op n tail => op ≠ .ret ∧ Aligned op n s ∧ NonCall op ∧
    requireStep (execute op n s) (fun t =>
      t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ alignedPre target t tail)

/-- A decoded block with the alignment precondition preserves alignment
and the return target at every point of every prefix before RET. -/
theorem aligned_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {r : Nat → Word} {f : Flags} {fs target : Word}
    (ok : alignedPre target ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ b) :
    PrefixSafe ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ target := by
  induction fuel generalizing off b r f fs with
  | zero => contradiction
  | succ k ih =>
    rw [decodeBlock] at decoded
    let start : State := ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      simp only [h] at decoded
      split at decoded
      · rename_i ret
        obtain ⟨rfl, rfl⟩ := ret
        cases Option.some.inj decoded
        rw [alignedPre] at ok
        exact prepend (s := start) (op := .ret) (n := 1) (fetch_of_decodeAt mapped h)
          ok.1 trivial (fun _ => ok.2) (fun ne => (ne rfl).elim)
      · split at decoded
        · cases Option.some.inj decoded
          rw [alignedPre] at ok
          apply prepend (s := start) (op := op) (n := n) (fetch_of_decodeAt mapped h)
            ok.2.1 ok.2.2.1 (fun eq => (ok.1 eq).elim)
          intro _ u step
          have tail := ok.2.2.2
          rw [step] at tail
          exact tail
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [alignedPre] at ok
          apply prepend (s := start) (op := op) (n := n) (fetch_of_decodeAt mapped h)
            ok.2.1 ok.2.2.1 (fun eq => (ok.1 eq).elim)
          rintro _ ⟨pc, regs, flags, mem, fs'⟩ effect
          have remain := ok.2.2.2
          rw [effect, requireStep] at remain
          obtain ⟨hp, hm, remaining⟩ := remain
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          exact ih _ _ rest remaining

open Lean Meta Elab Tactic

/-- Compute an x86 block from its mapped bytes and expose its alignment
requirements, stopping at a branch, write, return or requested join. -/
elab "align_x86 " mapping:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  applyBlock mapping cuts ``PrefixSafe ``BtcLean.Impl.ISA.X86.State.mk ``aligned_block decodeBlock
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [alignedPre, Aligned, AlignedOperand, NonCall,
      requireStep,
      execute, source, write, put_apply, resize, addressOf, Flags.test, Flags.below,
      Flags.sign, Flags.zero, signedValue, Option.map, Option.getD, Option.bind, bind, pure,
      ↓reduceIte, State.pc, State.regs, State.mem, State.fsBase, State.flags,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.and_self,
      BitVec.xor_self, BitVec.shiftLeft_zero, true_and, and_true]))

#assert_axioms aligned_block
#assert_axioms PrefixSafe.out
#assert_axioms PrefixSafe.noCall

end BtcLean.Impl.ISA.X86.Rattle
