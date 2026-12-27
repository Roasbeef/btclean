import BtcLean.Impl.ISA.RV64.WitnessStartLong
import BtcLean.Impl.ISA.RV64.WitnessStartLongStarted
import BtcLean.Impl.ISA.RV64.WitnessStartTail

/-!
  # The second half of verifyWitnessProgram for a long witness on RV64

  Checked claims:
  * `Chosen.finishes_long`: with a witness script that parses, the function adds it to the list,
    replaces the main stack, and returns nil exactly if no item is too long. The witness can have
    more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word Memory readLE)
open BtcLean.Impl.ISA.Loop (ScriptAt headless)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (payCost)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {arr text main : Word} {e depth fee turn copy cost size capacity rate d n rows : Nat}
  {rest front : List Item} {t : State} {m heap : Memory} {post : State → Prop}

/-- What the function takes from the heap at most for `n` items on the main stack. -/
def Ask.longPrice (A : Ask) (turn rate n : Nat) : Nat :=
  payCost A.G.H + turn + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * n * rate) +
    A.G.H.charge (24 * n) + A.G.H.charge 24

/-- The changes of the function, with the header of the main stack. -/
abbrev Ask.longWrites (A : Ask) : List (Word × Nat) := (A.G.vm + 288, 24) :: A.rs

/-- The way out after setStack is a way out of the whole call. -/
theorem Restocked.leaves {more : Nat} {link : Word} (h : Restocked A J cost main rows m)
    (L : Leaving (A.moved J m main rows).G A.f (A.moved J m main rows).rs more link t) :
    Leaving A.G A.f A.longWrites (cost + more) link t :=
  ⟨L.1, L.2.1, L.2.2.1, h.spends L.2.2.2⟩

/-- A range that the function writes itself lies outside of the header of the main stack. -/
private theorem own_bare (H : Seated A lib e depth fee) {r : Word × Nat} (mem : r ∈ A.own)
    {x : Word} (hit : Hits r x) : ¬Hits (A.G.vm + 288, 24) x := by
  intro inside
  obtain ⟨k, small, rfl⟩ := inside.offset
  dsimp only at small hit
  have S := H.stage
  by_cases low : k < 8
  · exact absurd hit (Nat.not_lt.mpr ((H.mine r mem).apart _ (S.fixed.1.2 k low)))
  by_cases high : k < 16
  · refine absurd (hits_offset (a := A.G.vm + 296) (n := 8) (i := k - 8) (by omega)) ?_
    rw [show A.G.vm + 296 + word (k - 8) = A.G.vm + 288 + word k by
      rw [show k = k - 8 + 8 by omega, word, word, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]
      bv_omega]
    exact Nat.not_lt.mpr (H.apart.2 r mem _ hit (A.G.vm + 296, 8) (.head _))
  · have := S.fixed.2.2 (k - 16) (by omega)
    rw [show A.G.vm + 304 + BitVec.ofNat 64 (k - 16) = A.G.vm + 288 + word k by
      rw [show k = k - 16 + 16 by omega, word, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]
      bv_omega] at this
    exact absurd hit (Nat.not_lt.mpr ((H.mine r mem).apart _ this))

/-- The new entry of the list survives a change of the header of the main stack. -/
theorem Relisted.entry_kept (R : Relisted A q J cost n script arr capacity text size t)
    (H : Seated A lib e depth fee) (L : LongNeeds A lib e depth fee d rate)
    (plain : Span (headless A.G.vm A.G.I) text script.length)
    (keep : ∀ x, headless A.G.vm (fun y => A.G.I y ∨ J y) x → heap x = t.mem x) :
    NewEngine.SliceAt heap (A.G.vm + 128) arr (word (A.count + 1)) (word capacity) ∧
      ScriptAt A.G.p (fun x => A.G.I x ∨ J x) heap arr A.count text size script := by
  have P := R.phase
  have I := R.listed
  -- A new input lies outside of the header.
  have bare {x : Word} (new : J x) : ¬Hits (A.G.vm + 288, 24) x := by
    intro inside
    rcases P.fresh x new with free | ⟨r, mem, hit⟩
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact free (L.header.safe.2 i lt).live
    · exact own_bare H mem hit inside
  have fields : Span (headless A.G.vm fun y => A.G.I y ∨ J y) (A.G.vm + 128) 24 :=
    ⟨I.fields.1, fun i lt => ⟨I.fields.2 i lt, own_bare H
      (List.mem_append_right _ (List.mem_singleton_self (A.G.vm + 128, 24))) (hits_offset lt)⟩⟩
  have at_ (o : Nat) (fits : o + 8 ≤ 24) :
      readLE heap (A.G.vm + 128 + word o) 8 = readLE t.mem (A.G.vm + 128 + word o) 8 :=
    Taproot.read_kept keep (fields.field o 8 fits)
  refine ⟨⟨(at_ 0 (by decide)).trans I.header.1, (at_ 8 (by decide)).trans I.header.2.1,
    (at_ 16 (by decide)).trans I.header.2.2⟩, ?_⟩
  have old := I.entry
  have thin : ScriptAt A.G.p (headless A.G.vm fun y => A.G.I y ∨ J y) t.mem arr A.count text size
      script := {
    lined := old.lined
    record := ⟨⟨old.record.1.1, fun i lt => ⟨(old.record.1.2 i lt).1,
      .inr (R.row.2 i lt), bare (R.row.2 i lt)⟩⟩, old.record.2⟩
    size := old.size
    code := ⟨⟨old.code.1.1, fun i lt => ⟨(old.code.1.2 i lt).1, .inl (plain.2 i lt).1,
      (plain.2 i lt).2⟩⟩, old.code.2⟩ }
  exact thin.kept fun x mem => ⟨mem.1, keep x mem⟩

/-- The function goes on with a witness script that parses. -/
theorem Chosen.finishes_long (C : Chosen A q J cost script text size t)
    (H : Asked A lib e depth fee turn copy) (which : q = keySite ∨ q = hashSite)
    (L : LongNeeds A lib e depth fee d rate) (items : A.items = front ++ rest)
    (less : front.length = q.less) (few : rest.length < 2 ^ 28)
    (plain : Span (headless A.G.vm A.G.I) text script.length)
    (cheap : cost ≤ payCost A.G.H + turn)
    (rich : A.longPrice turn rate rest.length ≤ A.G.H.room A.G.start)
    (good : ∀ u K arr capacity main rows, (∀ x ∈ rest, x.bytes.length ≤ 520) →
      LongStarted A K (A.longPrice turn rate rest.length) script arr capacity text size rest main
        rows u → Served A.G.p lib post u)
    (bad : ∀ u, (∃ x ∈ rest, 520 < x.bytes.length) →
      Leaving A.G A.f A.longWrites (A.longPrice turn rate rest.length) A.link u →
        u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have even : verify + word q.done &&& ~~~1 = verify + word q.done := by
    rcases which with rfl | rfl <;> decide
  unfold Ask.longPrice at rich good bad
  refine C.lists (n := rest.length) H.toSeated (which.imp_right .inl)
    (H.counted which items less) (C.site.phase.room (by omega))
    fun u arr capacity K _ R => ?_
  refine (R.stacks_long H.toSeated L even items few (R.phase.room (by omega))).bind
    fun v ⟨main, rows, whole, fits, keep, settled, S⟩ => ?_
  have program : Known A.G.p v.mem A.G.vm A.prog A.program.length := by
    have at_ (o : Nat) (inner : o + 8 ≤ 32) := whole.program H.fields H.stage.frame.held
      H.stage.read.1 (off := o) (k := 8) inner
    have one := at_ 0 (by decide)
    have two := at_ 8 (by decide)
    have three := at_ 16 (by decide)
    rw [show A.G.vm + 384 + word 0 = A.G.vm + 384 from BitVec.add_zero _] at one
    rw [show A.G.vm + 384 + word 8 = A.G.vm + 392 from BitVec.add_assoc _ _ _] at two
    rw [show A.G.vm + 384 + word 16 = A.G.vm + 400 from BitVec.add_assoc _ _ _] at three
    have k := H.known
    exact ⟨k.1, k.2.1, two.trans k.2.2.1, k.2.2.2.1, three.trans k.2.2.2.2.1,
      one.trans k.2.2.2.2.2⟩
  have left : A.G.H.room A.G.start ≤ A.G.H.room v.mem +
      (cost + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate)) :=
    whole.spent.grown.room
  have fixed := H.stage.fixed
  refine S.ends settled (S.calls settled which program) H.even le_rfl items fits.1
    (show 0 + A.G.H.charge (24 * rest.length) + A.G.H.charge 24 ≤ A.G.H.room v.mem by omega)
    (fun w short F => ?_) fun w long leaves some_ =>
      bad w long ((whole.leaves leaves).raise (fun _ mem => mem) (by
        change cost + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate) +
          (0 + A.G.H.charge (24 * rest.length) + A.G.H.charge 24) ≤ _
        omega)) some_
  have same : ∀ x, A.G.I x ∨ K x → w.mem x = v.mem x := fun x mem => F.same x (.inl mem)
  have change := (whole.next fixed F.leaves.2.2.2 same).raise
    (more := payCost A.G.H + turn + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate) +
      A.G.H.charge (24 * rest.length) + A.G.H.charge 24) (by
      change cost + A.G.H.charge 96 + (A.G.H.charge 24 + 3 * rest.length * rate) +
        (0 + A.G.H.charge (24 * rest.length)) ≤ _
      omega)
  obtain ⟨header, entry⟩ := R.entry_kept H.toSeated L plain (heap := w.mem) fun x mem =>
    (same x mem.1).trans (keep x mem)
  exact good w K arr capacity main rows short ⟨⟨F.leaves.1, F.leaves.2.1, F.leaves.2.2.1⟩, F.nil,
    change, header, entry, R.listed.away, F.stack, fits⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
