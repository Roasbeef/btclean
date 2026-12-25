import BtcLean.Impl.ISA.X86.PayToHashRestoreAny
import BtcLean.Impl.ISA.X86.WitnessStartAppend
import BtcLean.Impl.ISA.X86.WitnessStartRow

/-!
  # The longer list of scripts in verifyWitnessProgram on x86-64

  Checked claims:
  * After the script parses, the function appends it to the list of scripts.
  * If the list is full with two scripts, the runtime allocates a new one. If it
    has a free row, the function uses that row.
  * Then the function asks SetStack for the items of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Grows Image grow_call tables texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site}
  {sp g link vm main wit cap data room : Word} {depth d count len : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {v : Setup}

/-- The function appends the script and asks for the items of the witness. -/
theorem listed (site : c = short ∨ c = long) (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (grows : Grows p lib H d)
    (b : Stage p H layout (v.writes vm main) sp g depth I start s.mem
      (c.slice data room len (spilled vm wit cap link count)) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 8 + d ≤ depth) (run : Runs (here + word c.parsed) sp g s) (r0 : s.regs 0 = 0)
    (space : (v.count = 2 ∧ v.limit = 2) ∨ (v.count < v.limit ∧ v.limit < 2 ^ 31))
    (lined : v.list.toNat % 8 = 0) (free : Free p H ⟨sp, depth, layout.top⟩ I vm main v s.mem)
    (old : Source p H ⟨sp, depth, layout.top⟩ s.mem v.list (24 * v.count)) (few : c.less ≤ count)
    (rich : H.charge 96 ≤ H.room s.mem) :
    Served p lib (fun u => ∃ m new limit,
      Stage p H layout (v.writes vm main) sp g depth I start s.mem
        (spilled vm wit cap link count) (H.charge 96) m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main
        (({ v with list := new, count := v.count + 1, limit := limit } : Setup).fields main) ∧
      Enters btcdAMD64SetStackBase (here + word c.filled) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = wit ∧ u.regs 1 = word (count - c.less)) ∧
      SliceAt m (new + word (24 * v.count)) data (word len) room ∧
      Row p H ⟨sp, depth, layout.top⟩ I vm main v new s.mem m) s := by
  have user := image.user
  have mine : ∀ r ∈ PayToHash.movedWords vm, r ∈ v.writes vm main :=
    fun _ mem => List.mem_append_right _ (List.mem_append_left _ mem)
  have ⟨asks, lists, appends, fits⟩ : Asks c ∧ Lists c ∧ Appends c ∧ Fits c := by
    rcases site with rfl | rfl
    · exact ⟨short_asks, short_lists, short_appends, short_fits⟩
    · exact ⟨long_asks, long_lists, long_appends, long_fits⟩
  have place {new : Word} {m : Memory}
      (R : Row p H ⟨sp, depth, layout.top⟩ I vm main v new s.mem m) :
      (∀ i, i < 24 → ¬H.live s.mem (new + word (24 * v.count) + word i)) ∨
        (new + word (24 * v.count), 24) ∈ v.writes vm main :=
    R.fresh.imp_right (List.mem_append_left _)
  rcases space with ⟨two, full⟩ | more
  swap
  · refine .block (fits b.kept e code user run r0 more) fun t ⟨run, same, args⟩ => ?_
    have R := free.row (first := s.mem) more.1 lined
    have own := R.own
    have put := place R
    rw [← same] at b e own put
    refine .block (appends b e mine code user image.opcodes (by omega) run args own put R.apart.1
      few) fun x ⟨m, b, e, at_, args, header, own⟩ => .done ⟨m, v.list, v.limit, ?_, e, at_, args,
        header, { R with own := own }⟩
    rw [same] at b
    exact b.weaken (Nat.zero_le _)
  have grow := image.code (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice) (by simp [texts])
  have type := image.data (GoElement.bytes.base, GoElement.bytes.image) (by simp [tables])
  rw [two] at old
  refine .block (asks b.kept e code user (by omega) run r0 full two)
    fun t ⟨at_, t0, size, t6⟩ => ?_
  refine grow_call grows b.kept at_ grow deep (by rcases site with rfl | rfl <;> decide) type t0
    size t6 old (by omega) (by rcases site with rfl | rfl <;> exact of_decide_eq_true rfl)
    (by decide) fun u run k u3 u1 own new even _ => ?_
  have R : Row p H ⟨sp, depth, layout.top⟩ I vm main v (u.regs 0) s.mem u.mem :=
    .fresh_part e own new.free new.free (by omega) even
  have b := b.turn k
  refine .block (lists b (e.kept k) mine code user image.opcodes run rfl u3 u1 own)
    fun w ⟨run, b, e, own, args⟩ => ?_
  have row := PayToHash.part_owned own (24 * v.count) 24 (by omega)
  refine .block (appends (v := { v with list := u.regs 0, limit := 4 }) b e mine code user
    image.opcodes (by omega) run (by rw [two]; exact args) row (place R) R.apart.1 few)
    fun x ⟨m, b, e, at_, args, header, own⟩ =>
      .done ⟨m, u.regs 0, 4, by simpa using b, e, at_, args, header, { R with own := own }⟩

end BtcLean.Impl.ISA.X86.WitnessStart
