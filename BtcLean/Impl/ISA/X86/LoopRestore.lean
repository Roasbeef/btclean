import BtcLean.Impl.ISA.X86.LoopFirst
import BtcLean.Impl.ISA.X86.LoopMiddle
import BtcLean.Impl.ISA.X86.PayToHashRestoreAny

/-!
  # The stack and the list for the redeem script on x86-64

  After the check of the output script Step parses the redeem script. Then it
  appends this script to the list of scripts, and it puts the other items of the
  saved stack back on the main stack.

  Checked claims:
  * If the redeem script parses, then Step gets to the place where all cases of
    the end of a script meet. A new list has the redeem script as its third
    entry, and the main stack has the headers of the saved items.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {back q : Word} {o : Nat → Word}
  {rest : List Item} {x : Item} {v : View} {cost d e fee : Nat} {S : Scripts} {s : State}
  {P : Word → Prop}

/-- Two spans in a row. -/
theorem span_join {b : Word} {k n : Nat} (one : Span P b k) (two : Span P (b + word k) n)
    (small : b.toNat + (k + n) ≤ 2 ^ 64) : Span P b (k + n) := by
  refine ⟨small, fun i lt => ?_⟩
  by_cases low : i < k
  · exact one.2 i low
  have := two.2 (i - k) (by omega)
  rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- The two entries of the list of scripts are inputs. -/
theorem list_inputs {I : Word → Prop} {p : Permissions} {table t1 t2 : Word} {c1 c2 : Nat}
    {b1 b2 : List UInt8} (low : table.toNat < 2 ^ 47) (one : ScriptAt p I m table 0 t1 c1 b1)
    (two : ScriptAt p I m table 1 t2 c2 b2) : Span (Seen p I) table 48 := by
  have first := one.record.1
  rw [show table + word (24 * 0) = table from BitVec.add_zero _] at first
  have second := two.record.1
  exact span_join (k := 24) (n := 24) first second (by omega)

/-- From the check of the output script to the place where all cases of the end
of a script meet. -/
theorem restores (N : TurnNeeds j lib d S) (C : HashNeeds j lib e fee)
    (M : Middle j w back o q (x :: rest) v cost m s.mem) (two : j.pl.count = 2)
    (list : v.list = j.pl.table ∧ v.count = 2 ∧ v.limit = 2) (items : v.items ≤ 1000)
    (valid : Spend.Parses x.bytes) (rich : j.H.charge 96 + j.H.charge 24 ≤ j.H.room s.mem)
    (run : Runs (btcdAMD64EngineStepBase + word 655) (w.a.sp - word 248) w.g s)
    (r0 : s.regs 0 = 0) :
    Served j.p lib (fun t => ∃ new heap,
      Runs (btcdAMD64EngineStepBase + word 1220) (w.a.sp - word 248) w.g t ∧
      t.regs 2 = j.pl.vm ∧
      Middle j w back o q (x :: rest)
        { v with list := new, count := 3, limit := 4, items := rest.length }
        (cost + (j.H.charge 96 + j.H.charge 24)) m t.mem ∧
      (∀ i, i < 96 → j.H.live t.mem (new + word i) ∧ ¬j.H.live m (new + word i)) ∧
      new.toNat % 8 = 0 ∧ Span j.p.readable new 96 ∧
      SliceAt t.mem (new + 48) x.ptr (word x.bytes.length) (word x.cap) ∧
      Rows heap q (x :: rest) ∧
      ∀ i, i < rest.length → PayToHash.Copied t.mem heap j.pl.main q i) s := by
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have deep := C.deep
  have deep' := N.deep
  have image := C.image _ _ h.extra
  have few : rest.length < 1000 := M.saved.stack.2.1
  have one : v.saved = (q, word (rest.length + 1), word (rest.length + 1)) :=
    Prod.ext ((M.engine.holds (264, 8, v.saved.1) (by simp)).symm.trans M.saved.first)
      (Prod.ext ((M.engine.holds (272, 8, v.saved.2.1) (by simp)).symm.trans M.saved.stack.1)
        ((M.engine.holds (280, 8, v.saved.2.2) (by simp)).symm.trans M.saved.cap))
  have entry := N.entry _ _ M.extra
  have low : j.pl.table.toNat < 2 ^ 47 := by
    have input := (entry 0 (by omega)).record.1.2 0 (by decide)
    rw [show j.pl.table + word (24 * 0) + BitVec.ofNat 64 0 = j.pl.table by
      simp only [word, Nat.mul_zero, BitVec.add_zero]] at input
    exact image.user _ (.inl input.1)
  obtain ⟨place, apart, _⟩ := M.apart (list_inputs low (entry 0 (by omega)) (entry 1 (by omega)))
  rw [← list.1] at place apart
  refine (PayToHash.Tail.grow_step held_turn image C.calls ⟨M.kept, .refl⟩ M.engine (by omega) run
    r0 ⟨list.2.1, list.2.2⟩ place apart one few M.redeem valid (by omega)).bind
    fun t ⟨m1, new, b1, e1, at1, args, header, fresh, even⟩ => ?_
  change Served j.p lib _ t
  have M1 := M.went (b1.widen fun _ mem => List.mem_append_left _ mem) e1 rfl
  obtain ⟨copy, engine, table⟩ := M1.apart (M1.saved.rows.mono fun _ s => s)
  have front {P : Word → Prop} (span : Span P q (24 * (x :: rest).length)) :
      Span P q (24 * rest.length) :=
    PayToHash.span_front span (by rw [List.length_cons]; omega)
  have room1 := b1.effect.grown.room
  refine (PayToHash.Tail.restore_run held_turn image (N.clear _ _ h.extra).needs
    (first := m1) (cost := 0) ⟨b1.kept, .refl⟩ e1 (by omega) at1 args (by omega) items
    ⟨front copy.1, front copy.2.1, front copy.2.2⟩
    (fun r mem i lt => engine r mem i (by rw [List.length_cons]; omega))
    (fun i lt => table i (by rw [List.length_cons]; omega)) (by omega)).bind
    fun u ⟨run2, self2, b2, e2, copies⟩ => ?_
  change Served j.p lib _ u
  have M2 := M1.went b2 e2 rfl
  have source : Source j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ m1 (new + 48)
      24 := by
    have own := fresh.owned M.kept.frame
    exact .owned (PayToHash.part_owned own 48 24 (by decide))
  have clear : Clear (PayToHash.engineWrites j.pl.vm j.pl.main) (new + 48) 24 := by
    intro r mem i lt
    by_contra! inside
    have own : GoOwned j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I r.1 r.2
        s.mem := by
      rcases List.mem_append.mp mem with mem | mem
      · exact M.engine.own r mem
      · obtain rfl := List.mem_singleton.mp mem
        exact M.engine.table
    obtain ⟨k, small, eq⟩ := Hits.offset (r := r) inside
    refine fresh.free (48 + i) (by omega) ?_
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    change j.H.live s.mem (new + 48 + BitVec.ofNat 64 i)
    rw [← eq]
    exact (own.safe.2 k small).live
  have same := (b2.far source clear).2
  refine .done ⟨new, m1, run2, self2, ?_, fun i lt => ⟨b2.effect.grown.live _ (fresh.live i lt),
    fun was => fresh.free i lt (M.spent.grown.live _ was)⟩, even, fresh.read, ?_,
    M1.saved.stack.2.2.1, copies⟩
  · have eq : cost + j.H.charge 96 + (0 + j.H.charge 24) =
        cost + (j.H.charge 96 + j.H.charge 24) := by omega
    rwa [eq] at M2
  · have := PayToHash.Same.header (k := 0) same (by decide)
      (by rwa [show new + 48 + word (24 * 0) = new + 48 from BitVec.add_zero _])
    rwa [show new + 48 + word (24 * 0) = new + 48 from BitVec.add_zero _] at this

end BtcLean.Impl.ISA.X86.Loop
