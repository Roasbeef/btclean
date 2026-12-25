import BtcLean.Impl.ISA.X86.PayToHashAppend
import BtcLean.Impl.ISA.X86.WitnessStartSite

/-!
  # The new script of a version-zero program on x86-64

  Checked claims:
  * If the list of scripts is full, then the function asks for a longer one.
  * It stores the slice of the script in the last entry of the new list and
    asks SetStack for the items of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine movedWords)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (fresh_store engine_store)

set_option maxRecDepth 32768

/-- The address of the write barrier flag, as the code computes it. -/
theorem barrier : here + 8702128#64 = btcdAMD64Barrier := by decide

/-- The script parses and the list holds two scripts without more room. The
function asks for a longer list. -/
def Asks (c : Site) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room : Word}
    {depth count len cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : Setup},
    Kept p H layout sp g depth I start first
      (c.slice data room len (spilled vm wit cap link count)) cost s.mem →
    Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main) →
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p → 8 ≤ depth →
    Runs (here + word c.parsed) sp g s → s.regs 0 = 0 → v.limit = 2 → v.count = 2 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64GrowSliceBase (here + word c.grown) sp g s.mem u ∧ u.regs 0 = v.list ∧
      (u.regs 3 = word 3 ∧ u.regs 1 = word 2 ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base

/-- Run the test of the capacity. -/
macro (name := startAsk) "start_ask" : tactic => `(tactic| (
  intro p H sp g link vm main wit cap data room depth count len cost I start first s v h e code
    user deep run r0 full two
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 392 8 vm, field% e 128 8 (v.list), field% e 136 8 (word v.count),
    field% e 144 8 (word v.limit), full, two]
  refine ⟨h.get user 392 8 (by decide), e.get user 144 8 (by decide),
    e.get user 136 8 (by decide), e.get user 128 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    ⟨(by decide : word 2 + 1 = word 3), rfl, rfl⟩, (by decide : here + 2319040#64 = _)⟩))

/-- The place for a key hash. -/
theorem short_asks : Asks short := by start_ask

/-- The place for a script hash. -/
theorem long_asks : Asks long := by start_ask

/-- The function puts the new list into the engine. -/
def Lists (c : Site) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room new : Word}
    {rs : List (Word × Nat)} {depth count len cost : Nat} {I : Word → Prop} {start first : Memory}
    {s : State} {v : Setup},
    Stage p H layout rs sp g depth I start first
      (c.slice data room len (spilled vm wit cap link count)) cost s.mem →
    Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main) →
    (∀ r ∈ movedWords vm, r ∈ rs) →
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p →
    Opcodes p I start → Runs (here + word c.grown) sp g s → s.regs 0 = new →
    s.regs 3 = word 3 → s.regs 1 = word 4 →
    GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 s.mem →
    CheckedArrives p s fun u => Runs (here + word c.roomy) sp g u ∧
      Stage p H layout rs sp g depth I start first
        (c.slice data room len (spilled vm wit cap link count)) cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with list := new, limit := 4 } : Setup).fields main) ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 u.mem ∧
      (u.regs 0 = vm ∧ u.regs 2 = new ∧ u.regs 3 = word 3)

/-- Run the stores to the engine. -/
macro (name := startStore) "start_store" roomy:num : tactic => `(tactic| (
  intro p H sp g link vm main wit cap data room new rs depth count len cost I start first s v b e
    mine code user tables run r0 r3 r1 own
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text $roomy run [known% k 392 8 vm]
  refine ⟨k.get user 392 8 (by decide), ?_⟩
  have own0 := own
  have e0 := e
  refine e.write user mine b code 144 8 (({ v with limit := 4 } : Setup).fields main) rfl rfl
    (by decide) (fun q => (read_word _ _ q).trans r1) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have quiet : readLE m btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text $roomy run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text $roomy run []
  have own0 := own
  have e0 := e
  refine e.write user mine b code 128 8 (({ v with list := new, limit := 4 } : Setup).fields main)
    rfl rfl
    (by decide) (fun q => (read_word _ _ q).trans r0) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have k := b.kept
  go_step text $roomy run [known% k 392 8 vm]
  exact ⟨k.get user 392 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, b, e, own, rfl, r0, r3⟩))

/-- The place for a key hash. -/
theorem short_lists : Lists short := by start_store 328

/-- The place for a script hash. -/
theorem long_lists : Lists long := by start_store 999

end BtcLean.Impl.ISA.X86.WitnessStart
