import BtcLean.Impl.ISA.X86.WitnessStartDeepFinishes
import BtcLean.Impl.ISA.X86.WitnessStartKey
import BtcLean.Impl.ISA.X86.WitnessStartParsed

/-!
  # verifyWitnessProgram with more than 1,000 witness items on x86-64

  Checked claim: `start_deep`: btcd's verifyWitnessProgram returns for every version-zero program
  and every witness with more than 1,000 items. If the program starts a script, it returns nil, and
  this script and its stack are in the engine, maybe in a new and longer table. Otherwise it returns
  an error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Starts sent starts_key starts_other)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine RowPrice)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main wit cap : Word}
  {depth d fee e turn pay rate : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {v : Setup} {items : List Item} {program : List UInt8}

/-- The ranges that the function may change if the items do not fit in the table of the main
stack. The header of this stack is one of them. -/
abbrev Setup.deepWrites (v : Setup) (vm main : Word) : List (Word × Nat) :=
  (vm + 288, 24) :: v.writes vm main

/-- The function after its entry, for a program of any size. -/
theorem opened_deep (T : Tools p lib H d fee e turn I start)
    (message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ pay) (grows : GrowsRows p lib H d)
    (price : RowPrice H rate) (G : Given p I s.mem wit v program items)
    (many : 1000 < items.length)
    (b : Stage p H layout (v.writes vm main) sp g depth I start first
      (spilled vm wit cap link items.length) 0 s.mem)
    (E : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 first)
    (deep : 360 + d ≤ depth ∧ 8 + e ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 102) sp g s)
    (regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
      s.regs 1 = word items.length)
    (rich : pay + deepCost H rate (items.length - 1) ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout (v.deepWrites vm main) sp g depth I start first [(384, 8, link)]
        (pay + deepCost H rate (items.length - 1)) t.mem ∧
      Deepened p H I vm main v program items first t) s := by
  have most := message 0 (by decide)
  have wide := G.size
  have few := G.few.1
  have left := b.effect.grown.room
  have found : (384, 8, link) ∈ spilled vm wit cap link items.length :=
    List.mem_of_getElem? (i := 4) rfl
  have ends {t : State} (no : Refusal p H sp g link depth I start vm main v program items pay
      first t) : Runs link (sp + word 392) g t ∧
        Stage p H layout (v.deepWrites vm main) sp g depth I start first [(384, 8, link)]
          (pay + deepCost H rate (items.length - 1)) t.mem ∧
        Deepened p H I vm main v program items first t :=
    ⟨no.1, (no.2.1.widen fun _ => .tail _).weaken (by omega), .inl no.2.2⟩
  by_cases key : program.length = 20
  · refine .block (miscounts ⟨run, b.kept, regs⟩ T.code (wide.1.trans key) (by omega) (by omega))
      fun t ⟨run, same⟩ => ?_
    rw [← same] at b left
    exact (refused T count_fills count_ends (by decide) canonical (by omega) b found run
      (by omega) (by omega) fun _ _ starts => by
        have := ((starts_key key).mp starts).1
        omega).mono fun _ => ends
  by_cases hash : program.length = 32
  · refine (hash_opens T message G b E F deep canonical run regs hash (by omega)).bind
      fun t out => ?_
    change Served p lib _ t
    rcases out with no | ⟨x, rest, h⟩
    · exact .done (ends no)
    obtain ⟨same, only⟩ := h.starts hash
    have size : items.length - 1 = rest.length := by rw [h.split]; rfl
    rw [size] at rich ⊢
    have b1 := h.stage
    have left1 := b1.effect.grown.room
    have G1 := h.given
    obtain ⟨span, stored, fits, limit⟩ := G1.witness.bytes x (by rw [h.split]; exact .head _)
    refine (deep_finishes T.image T.code T.calls T.error T.needs grows price b1.rebase h.engine
      (header.after b1.effect.grown) (by omega) canonical h.run h.nil G1.some' G1.space G1.lined
      h.free G1.old G1.witness (front := [x]) h.split rfl (by omega) G1.few.2 span stored
      ⟨fits, limit, by have := h.short; omega⟩ (by omega)).mono
      fun u ⟨run, b2, out⟩ => ⟨run, ((b1.widen fun _ => .tail _).join b2).weaken (by omega), ?_⟩
    rcases out with ⟨bad, x, mem, long⟩ | ⟨nil, all, new, limit, table, cap, S⟩
    · exact .inl ⟨bad, fun script stack starts =>
        absurd (only script stack starts x mem) (Nat.not_le.mpr long)⟩
    · exact .inr ⟨nil, new, limit, _, _, _, rest, table, cap, same all, by rw [h.split]; rfl,
        S.before b1.effect.grown⟩
  refine .block (missizes ⟨run, b.kept, regs⟩ T.code (by omega) (by omega) (by omega))
    fun t ⟨run, same⟩ => ?_
  rw [← same] at b left
  exact (refused T size_fills size_ends (by decide) canonical (by omega) b found run
    (by omega) (by omega) fun _ _ => starts_other key hash).mono fun _ => ends

/-- Every run of the function with more than 1,000 items on a version-zero program. The header of
the stack is no input. -/
theorem start_deep
    (enter : GoEnter p H depth 40 here btcdAMD64VerifyWitnessProgram I start s)
    (T : Tools p lib H d fee e turn I start)
    (message : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ pay) (grows : GrowsRows p lib H d)
    (price : RowPrice H rate) (G : Given p I s.mem wit v program items)
    (many : 1000 < items.length)
    (E : Engine p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main (v.fields main))
    (F : Free p H ⟨s.regs 4, depth, 40⟩ I vm main v s.mem)
    (header : GoOwned p H ⟨s.regs 4, depth, 40⟩ I (vm + 288) 24 s.mem)
    (deep : 744 + d ≤ depth ∧ 392 + e ≤ depth)
    (regs : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word items.length ∧ s.regs 7 = cap)
    (rich : pay + deepCost H rate (items.length - 1) ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) (v.deepWrites vm main ++ [(s.regs 4 + 8, 32)])
        (pay + deepCost H rate (items.length - 1)) s.mem t.mem ∧
      Deepened p H I vm main v program items s.mem t) s := by
  have user := T.image.user
  obtain ⟨r0, r3, r1, r7⟩ := regs
  have upper : layout.top ≤ 384 + 40 := by decide
  have fits : 384 + (depth - 384) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 384)
    (rs := v.deepWrites vm main) enter fits (by decide)
  have E : Engine p H ⟨sp, depth - 384, layout.top⟩ I s.mem vm main (v.fields main) := by
    subst down
    exact E.callee (k := 384) enter.frame fits upper
  have F : Free p H ⟨sp, depth - 384, layout.top⟩ I vm main v s.mem := by
    subst down
    exact F.callee (k := 384) enter.frame fits upper
  have header : GoOwned p H ⟨sp, depth - 384, layout.top⟩ I (vm + 288) 24 s.mem := by
    subst down
    exact header.callee (k := 384) enter.frame fits upper
  refine .block (opens b.kept E T.code user run r0 r3 r1 r7 G.some') fun t ⟨run, k, regs⟩ => ?_
  refine (opened_deep T message grows price (G.kept fun y mem =>
    (k.frame.same y mem).trans (enter.frame.same y mem).symm) many (Stage.turn ⟨b.kept, .refl⟩ k)
    (E.kept k) (F.after k.effect.grown) header (by omega) enter.canonical run regs rich).mono
      fun y ⟨run, b, out⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact ⟨back, effect, out⟩

end BtcLean.Impl.ISA.X86.WitnessStart
