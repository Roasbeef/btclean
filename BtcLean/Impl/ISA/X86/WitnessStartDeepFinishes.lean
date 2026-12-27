import BtcLean.Impl.ISA.X86.WitnessStartDeepEnds
import BtcLean.Impl.ISA.X86.WitnessStartStowed

/-!
  # From a parsed script to the return, for any number of items on x86-64

  This is the end of verifyWitnessProgram for a witness script whose stack may not fit in the
  table of the main stack.

  Checked claim: `deep_finishes`: the function returns an error exactly if an item is too long.
  Else the script and its stack are in place.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory)
open BtcLean.Impl.ISA.Loop (Loose Witnessed loose_kept)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Engine Image RowPrice longWrites)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main wit cap text : Word}
  {depth d fee room rate : Nat} {I : Word → Prop} {start : Memory} {s : State} {v : Setup}
  {items front rest : List Item} {script : List UInt8}

/-- What the function takes from the heap after the script parses, for `n` items. A row of a new
table costs at most `rate`. -/
abbrev deepCost (H : GoHeap) (rate n : Nat) : Nat :=
  H.charge 96 + (H.charge 24 + 3 * n * rate) + (H.charge (24 * n) + H.charge 24)

/-- From the return of checkScriptParses to the return of the function. The header of the stack is
no input. -/
theorem deep_finishes (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start) (needs : StackNeeds p lib H d I start)
    (grows : GrowsRows p lib H d) (price : RowPrice H rate)
    (b : Stage p H layout (v.writes vm main) sp g depth I start s.mem
      (long.slice text (word room) script.length (spilled vm wit cap link items.length)) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 288) 24 s.mem)
    (deep : 320 ≤ depth ∧ 184 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word long.parsed) sp g s) (r0 : s.regs 0 = 0) (some' : v.data ≠ 0)
    (space : (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ v.limit < 2 ^ 31))
    (lined : v.list.toNat % 8 = 0) (free : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (old : Span (Seen p I) v.list (24 * v.count))
    (witness : Witnessed p I s.mem wit items) (split : items = front ++ rest)
    (less : front.length = long.less) (small : rest.length < 2 ^ 29) (short : v.items ≤ 1000)
    (place : Span (Seen p I) text script.length) (stored : Stored text script s.mem)
    (size : script.length ≤ room ∧ room < 2 ^ 63 ∧ script.length < 2 ^ 31)
    (rich : deepCost H rate rest.length ≤ H.room s.mem) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Stage p H layout ((vm + 288, 24) :: v.writes vm main) sp g depth I start s.mem
        [(384, 8, link)] (deepCost H rate rest.length) t.mem ∧
      ((t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length) ∨
        (t.regs 0 = 0 ∧ (∀ x ∈ rest, x.bytes.length ≤ 520) ∧ ∃ new limit table more,
          Stowed p H I vm main v new limit text room script rest table more s.mem t.mem))) s := by
  have count : items.length = long.less + rest.length := by rw [split, List.length_append, less]
  unfold deepCost at rich ⊢
  refine (listed (.inr rfl) image code calls.grows b e (by omega) run r0 space lined free
    (input_apart b.kept e old).1 (by omega) (by omega)).bind
    fun t ⟨m1, new, limit, b1, e1, at1, args, slice, row⟩ => ?_
  change Served p lib _ t
  rw [count, Nat.add_sub_cancel_left] at args
  have low : Witnessed p I s.mem wit rest := (split ▸ witness).below
  have keep : ∀ x, I x → I x ∧ m1 x = s.mem x := fun x mem =>
    ⟨mem, (b1.kept.frame.same x mem).trans (b.kept.frame.same x mem).symm⟩
  have low1 := low.kept keep
  obtain ⟨copy, clear⟩ := input_apart b1.kept e1 low1.table
  have left1 := b1.effect.grown.room
  have header1 := header.after b1.effect.grown
  have far : Clear (longWrites vm main) wit (24 * rest.length) := fun r mem => by
    simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fun i lt => header1.apart _ (low1.table.2 i lt).2
    · exact clear _ (List.mem_append_right _ (.head _))
  refine (fills_long (old := v.items) (first := m1) (cost := 0)
    (E := ({ v with list := new, count := v.count + 1, limit := limit } : Setup).others) image needs
    grows price ⟨b1.kept, .refl⟩ (e1.forget fun q mem => ?_) (by simp) header1
    ⟨e1.holds (288, 8, main) (by field_mem), e1.holds (296, 8, word v.items) (by field_mem),
      e1.holds (304, 8, word 1003) (by field_mem)⟩ (fun _ mem => mem) (of_decide_eq_true rfl) deep
    (by decide) at1 args small short copy far (by omega)).bind
    fun u ⟨run2, b3, e2, table, more, filled⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      field_mem
  change Served p lib _ u
  have left2 := b3.effect.grown.room
  have own : Source p H ⟨sp, depth, layout.top⟩ u.mem table (24 * rest.length) := by
    have room := filled.room.1
    rcases filled.place with ⟨rfl, rfl⟩ | ⟨new, _⟩
    · exact PayToHash.source_front (.owned e2.table) (by omega)
    · exact PayToHash.source_front (.owned (new.owned b1.kept.frame)) (by omega)
  have mid : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have base : vm + 288 + 0 = vm + 288 := BitVec.add_zero _
  have fields := filled.header
  unfold SliceAt at fields
  rw [base, mid] at fields
  refine .block (deep_reads b3.kept (by field_mem) e2 (by simp) code image.user
    (by omega) run2 some') fun x ⟨at2, x0⟩ => ?_
  have k3 := (b3.kept.forget (l' := [(384, 8, link)]) fun q one => by
    rw [List.mem_singleton.mp one]
    field_mem).rebase
  have header2 := header1.after b3.effect.grown
  have rows2 := rows_copied low1.rows filled.copies
  refine (deep_sized image code calls error k3 (.owned header2) ⟨fields.1, fields.2.1⟩ own
    (by omega) canonical at2 x0 small rows2
    (fun x mem => lt_of_le_of_lt (low1.bytes x mem).2.2.1 (low1.bytes x mem).2.2.2)
    (by omega)).mono fun w ⟨run3, k4, out⟩ => ?_
  have total := ((b1.widen (qs := (vm + 288, 24) :: v.writes vm main) fun _ => .tail _).join
    (b3.widen (qs := (vm + 288, 24) :: v.writes vm main) fun r mem => ?_)).turn k4
  swap
  · simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .head _
    · exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  refine ⟨run3, total.weaken (by omega), ?_⟩
  rcases out with ⟨nil, all⟩ | bad
  swap
  · exact .inl bad
  have apart : DisjointRead (new + word (24 * v.count)) 24 table (24 * more) := by
    rcases filled.place with ⟨rfl, rfl⟩ | ⟨fresh, _⟩
    · exact row.apart.2.flip
    · exact (GoHeap.free_apart fresh.free (row.own.safe.mono fun _ safe => safe.live)).flip
  have still : ∀ x, I x → w.mem x = s.mem x := fun x mem =>
    (total.kept.frame.same x mem).trans (b.kept.frame.same x mem).symm
  refine .inr ⟨nil, all, new, limit, table, more, {
    fields := (e2.kept k4).fields
    header := ?_
    fresh := fun x hit => ?_
    entry := ⟨row.lined, ⟨⟨row.own.read.1, fun i lt =>
      ⟨row.own.read.2 i lt, .inr (hits_offset lt)⟩⟩, ?_⟩, size,
        ⟨place.1, fun i lt => ⟨(place.2 i lt).1, .inl (place.2 i lt).2⟩⟩, fun i lt =>
          (still _ (place.2 i lt).2).trans (stored i lt)⟩
    rows := ?_
    items := fun x mem => Loose.short (loose_kept (low.bytes x mem) fun y one => ⟨one, still y one⟩)
      (all x mem)
    place := filled.place.imp_right fun new =>
      ⟨(new.1.before b1.effect.grown).after k4.effect.grown, new.2⟩
    apart := apart
    size := filled.room }⟩
  · have part (off : Nat) (fits : off + 8 ≤ 24) :=
      k4.word (.owned (PayToHash.part_owned header2 off 8 fits))
    exact ⟨(part 0 (by decide)).trans filled.header.1, (part 8 (by decide)).trans filled.header.2.1,
      (part 16 (by decide)).trans filled.header.2.2⟩
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    refine ⟨((row.own.safe.2 i lt).live |> (b3.turn k4).effect.grown.live _),
      row.fresh.imp (fun new was => new i lt was) fun mem => ⟨_, mem, hit⟩⟩
  · have same := ((b3.turn k4).far (.owned row.own) fun r mem => by
      simp only [longWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact row.apart.1.storeField 288 24 (by decide)
      · exact row.apart.2).2
    have at_ : new + word (24 * v.count) + word (24 * 0) = new + word (24 * v.count) :=
      BitVec.add_zero _
    have := PayToHash.Same.header (k := 0) same (by decide) (by rwa [at_])
    rwa [at_] at this
  · exact rows2.copied fun k lt y mem => by
      have own : Source p H ⟨sp, depth, layout.top⟩ u.mem (table + word (24 * k)) 24 :=
        PayToHash.part_source own (24 * k) 24 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact k4.load own 0 8 (by decide)
      · exact k4.load own 8 8 (by decide)
      · exact k4.load own 16 8 (by decide)

end BtcLean.Impl.ISA.X86.WitnessStart
