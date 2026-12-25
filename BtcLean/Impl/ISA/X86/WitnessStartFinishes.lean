import BtcLean.Impl.ISA.X86.WitnessStartEnded
import BtcLean.Impl.ISA.X86.WitnessStartListed
import BtcLean.Impl.ISA.X86.WitnessStartStacked

/-!
  # From a script that parses to the return of verifyWitnessProgram on x86-64

  Checked claims:
  * `input_apart`, `new_apart`: inputs and new objects lie apart from the records of
    the engine.
  * `finishes`: the function puts the script at the end of the list of scripts and
    the witness items on the main stack. It returns nil exactly if no item is too
    long.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Rows Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Engine Image Same engineWrites)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site} {L : Layout}
  {sp g link vm main wit cap text room : Word} {depth d fee cost len n : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : Setup} {l E : Fields}
  {items front rest : List Item} {b : Word}

/-- Inputs can be read, and they lie apart from the records of the engine. -/
theorem input_apart (k : Kept p H L sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E) (span : Span (Seen p I) b n) :
    Source p H ⟨sp, depth, L.top⟩ m b n ∧ Clear (engineWrites vm main) b n := by
  refine ⟨⟨span.mono fun _ s => s.1, span.mono fun x s => k.frame.safe x s.2,
    span.mono fun x s => k.frame.off x s.2⟩, fun r mem i lt => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact (e.own r mem).apart _ (span.2 i lt).2
  · obtain rfl := List.mem_singleton.mp mem
    exact e.table.apart _ (span.2 i lt).2

/-- Inputs also lie apart from the free row. -/
theorem input_clear {a : StackArea} {heap : Memory} (F : Free p H a I vm main v heap)
    (e : Engine p H a I m vm main E) (span : Span (Seen p I) b n) :
    Clear (v.writes vm main) b n := fun r mem i lt => by
  rcases List.mem_append.mp mem with mem | mem
  · exact (F r mem).1.apart _ (span.2 i lt).2
  rcases List.mem_append.mp mem with mem | mem
  · exact (e.own r mem).apart _ (span.2 i lt).2
  · obtain rfl := List.mem_singleton.mp mem
    exact e.table.apart _ (span.2 i lt).2

/-- A new object lies apart from all that the function may write. -/
theorem new_apart {a : StackArea} {heap : Memory} (F : Free p H a I vm main v m)
    (e : Engine p H a I m vm main E) (new : New p H b n m heap) :
    Clear (v.writes vm main) b n := by
  intro r mem i lt
  by_contra! inside
  have own : GoOwned p H a I r.1 r.2 m := by
    rcases List.mem_append.mp mem with mem | mem
    · exact (F r mem).1
    rcases List.mem_append.mp mem with mem | mem
    · exact e.own r mem
    · obtain rfl := List.mem_singleton.mp mem
      exact e.table
  obtain ⟨k, small, eq⟩ := Hits.offset (r := r) inside
  refine new.free i lt ?_
  change H.live m (b + BitVec.ofNat 64 i)
  rw [← eq]
  exact (own.safe.2 k small).live

/-- What the function takes from the heap after the script parses. -/
abbrev listCost (H : GoHeap) (n : Nat) : Nat :=
  H.charge 96 + H.charge 24 + (H.charge (24 * n) + H.charge 24)

/-- From the return of checkScriptParses to the return of the function. -/
theorem finishes (site : c = short ∨ c = long) (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start) (needs : StackNeeds p lib H d I start)
    (b : Stage p H layout (v.writes vm main) sp g depth I start s.mem
      (c.slice text room len (spilled vm wit cap link items.length)) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word c.parsed) sp g s) (r0 : s.regs 0 = 0) (some' : v.data ≠ 0)
    (space : (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ v.limit < 2 ^ 31))
    (lined : v.list.toNat % 8 = 0) (free : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (old : Span (Seen p I) v.list (24 * v.count))
    (witness : Witnessed p I s.mem wit items) (split : items = front ++ rest)
    (less : front.length = c.less) (few : items.length ≤ 1000) (short : v.items ≤ 1000)
    (rich : listCost H rest.length ≤ H.room s.mem) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout (v.writes vm main) sp g depth I start s.mem [(384, 8, link)]
        (listCost H rest.length) t.mem ∧
      ((t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length) ∨
        (t.regs 0 = 0 ∧ (∀ x ∈ rest, x.bytes.length ≤ 520) ∧ Rows t.mem main rest ∧
          ∃ new limit, Engine p H ⟨sp, depth, layout.top⟩ I t.mem vm main
              (({ v with
                list := new, count := v.count + 1, limit := limit, items := rest.length } :
                  Setup).fields main) ∧
            SliceAt t.mem (new + word (24 * v.count)) text (word len) room ∧
            Row p H ⟨sp, depth, layout.top⟩ I vm main v new s.mem t.mem))) s := by
  have size : items.length = c.less + rest.length := by rw [split, List.length_append, less]
  unfold listCost at rich ⊢
  refine (listed site image code calls.grows b e (by omega) run r0 space lined free
    (input_apart b.kept e old).1 (by omega) (by omega)).bind
    fun t ⟨m1, new, limit, b1, e1, at1, args, header, row⟩ => ?_
  change Served p lib _ t
  rw [size, Nat.add_sub_cancel_left] at args
  have low : Witnessed p I s.mem wit rest := (split ▸ witness).below
  have keep : ∀ x, I x → I x ∧ m1 x = s.mem x := fun x mem =>
    ⟨mem, (b1.kept.frame.same x mem).trans (b.kept.frame.same x mem).symm⟩
  have low1 := low.kept keep
  obtain ⟨copy, clear⟩ := input_apart b1.kept e1 low1.table
  have left1 := b1.effect.grown.room
  refine (stacked site image needs (first := m1) (cost := 0) ⟨b1.kept, .refl⟩ e1 deep at1 args
    (by omega) short copy (fun r mem => clear r (List.mem_append_left _ mem))
    (clear _ (List.mem_append_right _ (.head _))) (by omega)).bind
    fun u ⟨run2, b2, e2, copies⟩ => ?_
  change Served p lib _ u
  have left2 := b2.effect.grown.room
  have rows2 := rows_copied low1.rows copies
  refine (ended site image code calls error b2.kept e2 (by omega) canonical run2 some' rfl
    (by omega) rows2 (fun x mem => lt_of_le_of_lt (low1.bytes x mem).2.2.1 (low1.bytes x mem).2.2.2)
    (by omega)).mono fun w ⟨run3, k3, out⟩ => ?_
  have total := (b1.join (b2.widen fun _ => List.mem_append_right _)).turn k3
  have eq : H.charge 96 + (0 + H.charge 24) + (H.charge (24 * rest.length) + H.charge 24) =
      H.charge 96 + H.charge 24 + (H.charge (24 * rest.length) + H.charge 24) := by omega
  rw [eq] at total
  refine ⟨run3, total, ?_⟩
  rcases out with ⟨nil, all⟩ | bad
  swap
  · exact .inl bad
  refine .inr ⟨nil, all, ?_, new, limit, e2.kept k3, ?_, row.after (b2.turn k3).effect.grown⟩
  · exact rows2.copied fun k lt y mem => by
      have own : Source p H ⟨sp, depth, layout.top⟩ u.mem (main + word (24 * k)) 24 :=
        PayToHash.part_source (.owned e2.table) (24 * k) 24 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact k3.load own 0 8 (by decide)
      · exact k3.load own 8 8 (by decide)
      · exact k3.load own 16 8 (by decide)
  have same := ((b2.turn k3).far (.owned row.own) (engine_clear row.apart.1 row.apart.2)).2
  have at_ : new + word (24 * v.count) + word (24 * 0) = new + word (24 * v.count) :=
    BitVec.add_zero _
  have := Same.header (k := 0) same (by decide) (by rwa [at_])
  rwa [at_] at this

end BtcLean.Impl.ISA.X86.WitnessStart
