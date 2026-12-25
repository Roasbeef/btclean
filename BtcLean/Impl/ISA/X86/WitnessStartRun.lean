import BtcLean.Impl.ISA.X86.WitnessStartHashed
import BtcLean.Impl.ISA.X86.WitnessStartKey

/-!
  # verifyWitnessProgram for version zero on x86-64

  Checked claims:
  * `start_run`: btcd's verifyWitnessProgram returns for every version-zero program and
    every witness of at most 1001 items: a script and the 1000 items of its stack. If the program
    starts a script, it returns nil, and this script and its stack are in the engine. Otherwise it
    returns an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (sent starts_key starts_other)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main wit cap : Word}
  {depth d fee e turn pay copy : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {v : Setup} {items : List Item} {program : List UInt8}

/-- The function after its entry, for a program of any size. -/
theorem opened_runs (T : Tools p lib H d fee e turn I start) (P : Prices H pay copy)
    (G : Given p I s.mem wit v program items) (few : items.length ≤ 1001)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (spilled vm wit cap link items.length) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (deep : 360 + d ≤ depth ∧ 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 102) sp g s)
    (regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
      s.regs 1 = word items.length)
    (rich : startCost H pay copy ≤ H.room first) :
    Served p lib (Returned p H sp g link depth I start vm main v program items
      (startCost H pay copy) first) s := by
  have most : startCost H pay copy = pay + (H.charge 96 + H.charge 24 + (copy + H.charge 24)) :=
    rfl
  have script := P.script
  have two := P.stack 2 (by decide)
  have wide := G.size
  have left := b.effect.grown.room
  have found : (384, 8, link) ∈ spilled vm wit cap link items.length :=
    List.mem_of_getElem? (i := 4) rfl
  by_cases key : program.length = 20
  · by_cases count : items.length = 2
    · have cost : listCost H 2 = H.charge 96 + H.charge 24 + (H.charge (24 * 2) + H.charge 24) :=
        rfl
      exact (key_runs T G b E F (by omega) canonical run regs key count (by omega)).mono
        fun y ⟨run, b, out⟩ => ⟨run, b.weaken (by omega), out⟩
    · refine .block (miscounts ⟨run, b.kept, regs⟩ T.code (wide.1.trans key) count (by omega))
        fun t ⟨run, same⟩ => ?_
      rw [← same] at b left
      exact (refused T count_fills count_ends (by decide) canonical (by omega) b found run
        (by omega) (by omega) fun _ _ starts => count ((starts_key key).mp starts).1).mono
          fun _ no => no.returned le_rfl
  by_cases hash : program.length = 32
  · exact hash_runs T P G few b E F deep canonical run regs hash rich
  refine .block (missizes ⟨run, b.kept, regs⟩ T.code (by omega) (by omega) (by omega))
    fun t ⟨run, same⟩ => ?_
  rw [← same] at b left
  exact (refused T size_fills size_ends (by decide) canonical (by omega) b found run
    (by omega) (by omega) fun _ _ => starts_other key hash).mono fun _ no => no.returned le_rfl

/-- Every run of the function on a version-zero program. -/
theorem start_run
    (enter : GoEnter p H depth 40 here btcdAMD64VerifyWitnessProgram I start s)
    (T : Tools p lib H d fee e turn I start) (P : Prices H pay copy)
    (G : Given p I s.mem wit v program items) (few : items.length ≤ 1001)
    (E : Engine p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨s.regs 4, depth, 40⟩ I vm main v s.mem)
    (deep : 744 + d ≤ depth ∧ 392 + e ≤ depth)
    (regs : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧ s.regs 7 = cap)
    (rich : startCost H pay copy ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) (v.writes vm main ++ [(s.regs 4 + 8, 32)])
        (startCost H pay copy) s.mem t.mem ∧
      Outcome p H I vm main v program items s.mem t) s := by
  have user := T.image.user
  obtain ⟨r0, r3, r1, r7⟩ := regs
  have upper : layout.top ≤ 384 + 40 := by decide
  have fits : 384 + (depth - 384) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 384)
    (rs := v.writes vm main) enter fits (by decide)
  have E : Engine p H ⟨sp, depth - 384, layout.top⟩ I s.mem vm main (v.fields main) := by
    subst down
    exact E.callee (k := 384) enter.frame fits upper
  have F : Free p H ⟨sp, depth - 384, layout.top⟩ I vm main v s.mem := by
    subst down
    exact F.callee (k := 384) enter.frame fits upper
  refine .block (opens b.kept E T.code user run r0 r3 r1 r7 G.some') fun t ⟨run, k, regs⟩ => ?_
  have b := b.turn k
  have left := k.effect.grown.room
  refine (opened_runs T P (G.kept fun y mem =>
    (k.frame.same y mem).trans (enter.frame.same y mem).symm) few b (E.kept k)
    (F.after k.effect.grown) (by omega) enter.canonical run regs (by omega)).mono
      fun y ⟨run, b, out⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact ⟨back, effect, out⟩

end BtcLean.Impl.ISA.X86.WitnessStart
