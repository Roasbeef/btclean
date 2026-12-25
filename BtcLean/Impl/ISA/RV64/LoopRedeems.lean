import BtcLean.Impl.ISA.RV64.LoopChoose

/-!
  # From the output script to the redeem script on RV64

  After the check of the output script of a P2SH input Step parses the redeem
  script, adds it to the list and restores the saved stack.

  Checked claims:
  * If the redeem script does not parse, then the loop returns an error.
  * If it is empty, then the engine is done.
  * Else the loop calls Step for its first opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Script (Token)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {r : Nat → Word}
  {link back q : Word} {x : Item} {rest items : List Item} {cost more k : Nat} {S : Scripts}
  {s : State}

/-- The loop goes on after the output script `w` of a P2SH input. The redeem
script is `x`, and `rest` are the items below it. The memory `m` is the one at the
end of the output script. -/
def Resumed (j : Job) (w : Turn) (link : Word) (x : Item) (rest : List Item) (spare : Nat)
    (m : Memory) (t : State) : Prop :=
  Ready (j.under 256) w m ∧
    ((x.bytes = [] ∧ spare ≤ j.H.room t.mem ∧ Halted j w link rest m t) ∨
      ∃ arr, arr.toNat % 8 = 0 ∧ (∀ i < 96, ¬j.H.live m (arr + word i)) ∧ x.bytes ≠ [] ∧
        Round (Job.redeem j arr x) (w.start (Hits (arr, 72)) (rest.map Item.bytes) 0 spare)
          link t ∧
        Spare (Job.redeem j arr x) (w.start (Hits (arr, 72)) (rest.map Item.bytes) 0 spare) 4
          t.mem ∧
        ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem)

/-- A word of the engine survives changes that are apart from it. -/
theorem Middle.word_kept (M : Middle j w back link q items cost m heap) {rs : List (Word × Nat)}
    (s : GoSpent j.H w.a.sp rs more heap out) {z : Word × Nat} (mem : z ∈ lateWords j.pl)
    (off : Nat) (fits : off + 8 ≤ z.2) (away : Clear rs (z.1 + word off) 8) :
    readLE out (z.1 + word off) 8 = readLE heap (z.1 + word off) 8 :=
  s.read (((M.ready.late_own z mem).after M.spent.grown).safe.field off 8 fits) away

/-- From the check of the output script to the redeem script. -/
theorem Middle.redeems (M : Middle j w (btcdRV64ExecuteLoopBase + word 40) link q (x :: rest) cost m
      heap) (N : TurnNeeds j lib S) (code : ∀ v m, j.extra v.I m → RedeemCode (ground j v m) lib)
    (pay : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (need : 328 ≤ j.need)
    (top : 40 ≤ w.a.top) (closed : w.st.conditions = [])
    (quiet : readLE m (j.pl.vm + 392) 8 = 0 ∨ ∀ t ∈ Token.readAll x.bytes, Bare t.opcode)
    (records : Span (Seen j.p w.I) j.pl.table 48)
    (list : readLE heap (j.pl.vm + 128) 8 = j.pl.table ∧
      readLE heap (j.pl.vm + 136) 8 = 2 ∧ readLE heap (j.pl.vm + 144) 8 = 2)
    (count : readLE heap (j.pl.vm + 296) 8 = word k) (old : k ≤ 1000) {spare : Nat}
    (rich : x.bytes.length * j.fee + spare +
      (cost + j.fee + j.H.charge 96 + j.H.charge 24) ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (nil : r 10 = 0)
    (start : s.mem = m) :
    Served j.p lib (fun t => (¬Spend.Parses x.bytes ∧ Broke j w link s t) ∨
      (Spend.Parses x.bytes ∧ Resumed j w link x rest spare m t))
      ⟨btcdRV64EngineStepBase + 422, r, heap⟩ := by
  have enough : _ + w.spare ≤ j.H.room m := M.ready.enough
  have room0 : j.H.room m ≤ j.H.room heap + cost := M.spent.grown.room
  refine (M.parses N code pay need (by omega) stack thread nil start).bind fun t0 out => ?_
  rcases out with ⟨bad, broke⟩ | ⟨parsed, P⟩
  · exact .done (.inl ⟨bad, broke⟩)
  have room1 : j.H.room heap ≤ j.H.room t0.mem + j.fee := P.spent.grown.room
  have zero (y : Word) : y + word 0 = y := BitVec.add_zero y
  have list1 (off : Nat) (fits : off + 8 ≤ 24) :
      readLE t0.mem (j.pl.vm + 128 + word off) 8 = readLE heap (j.pl.vm + 128 + word off) 8 :=
    M.word_kept P.spent (.head _) off fits fun _ => nofun
  have l0 := list1 0 (by decide)
  have l1 := list1 8 (by decide)
  have l2 := list1 16 (by decide)
  rw [zero] at l0
  rw [BitVec.add_assoc] at l1 l2
  have count1 := M.word_kept P.spent (.tail _ (.head _)) 0 (show 0 + 8 ≤ 8 by decide) fun _ => nofun
  dsimp only at count1
  rw [zero] at count1
  refine (P.lists code records ⟨l0.trans list.1, l1.trans list.2.1, l2.trans list.2.2⟩
    (by omega)).bind fun t1 ⟨arr, L⟩ => ?_
  have room2 : j.H.room t0.mem ≤ j.H.room t1.mem + j.H.charge 96 := L.spent.grown.room
  have count2 := P.middle.word_kept L.spent (.tail _ (.head _)) 0 (show 0 + 8 ≤ 8 by decide)
    (.single (by
      dsimp only
      rw [zero]
      exact fields_apart j.pl.vm (i := 296) (n := 8) (j := 128) (k := 24) (by decide) (by decide)))
  dsimp only at count2
  rw [zero] at count2
  refine (L.refills code (by omega) (count2.trans (count1.trans count)) old (by omega)).bind
    fun t2 R => ?_
  refine Served.block (R.goes N top closed quiet parsed rich) fun t3 out => .done (.inr
    ⟨parsed, M.ready, ?_⟩)
  exact out.imp_right fun more => ⟨arr, R.lined, R.fresh, more⟩

end BtcLean.Impl.ISA.RV64.Loop
