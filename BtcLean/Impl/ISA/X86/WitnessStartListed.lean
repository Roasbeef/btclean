import BtcLean.Impl.ISA.X86.PayToHashRestoreAny
import BtcLean.Impl.ISA.X86.WitnessStartAppend

/-!
  # The longer list of scripts in verifyWitnessProgram on x86-64

  Checked claim: after the script parses, the function appends it to the list of
  scripts. The list has room for two scripts, so the runtime allocates a new one.
  Then the function asks SetStack for the items of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Grows Image engineWrites grow_call tables texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site}
  {sp g link vm main wit cap data room : Word} {depth d count len : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {v : Setup}

/-- The function appends the script and asks for the items of the witness. -/
theorem listed (site : c = short ∨ c = long) (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (grows : Grows p lib H d)
    (b : Stage p H layout (engineWrites vm main) sp g depth I start s.mem
      (c.slice data room len (spilled vm wit cap link count)) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 8 + d ≤ depth) (run : Runs (here + word c.parsed) sp g s) (r0 : s.regs 0 = 0)
    (list : v.limit = 2 ∧ v.count = 2)
    (old : Source p H ⟨sp, depth, layout.top⟩ s.mem v.list 48) (few : c.less ≤ count)
    (rich : H.charge 96 ≤ H.room s.mem) :
    Served p lib (fun u => ∃ m new,
      Stage p H layout (engineWrites vm main) sp g depth I start s.mem
        (spilled vm wit cap link count) (H.charge 96) m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main
        (({ v with list := new, count := 3, limit := 4 } : Setup).fields main) ∧
      Enters btcdAMD64SetStackBase (here + word c.filled) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = wit ∧ u.regs 1 = word (count - c.less)) ∧
      SliceAt m (new + 48) data (word len) room ∧ New p H new 96 s.mem m ∧
      new.toNat % 8 = 0) s := by
  have user := image.user
  have grow := image.code (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice) (by simp [texts])
  have type := image.data (GoElement.bytes.base, GoElement.bytes.image) (by simp [tables])
  have mine : ∀ r ∈ PayToHash.movedWords vm, r ∈ engineWrites vm main :=
    fun _ => List.mem_append_left _
  have ⟨asks, lists, appends⟩ : Asks c ∧ Lists c ∧ Appends c := by
    rcases site with rfl | rfl
    · exact ⟨short_asks, short_lists, short_appends⟩
    · exact ⟨long_asks, long_lists, long_appends⟩
  refine .block (asks b.kept e code user (by omega) run r0 list.1 list.2)
    fun t ⟨at_, t0, size, t6⟩ => ?_
  refine grow_call grows b.kept at_ grow deep (by rcases site with rfl | rfl <;> decide) type t0
    size t6 old (by omega) (by rcases site with rfl | rfl <;> exact of_decide_eq_true rfl)
    (by decide) fun u run k u3 u1 own new even _ => ?_
  have gap := new.clear e.whole
  have b := b.turn k
  refine .block (lists b (e.kept k) mine code user image.opcodes run rfl u3 u1 own)
    fun w ⟨run, b, e, own, args⟩ => ?_
  refine .block (appends b e mine code user image.opcodes (by omega) run args own new.free gap few)
    fun x ⟨m, b, e, at_, args, header, own⟩ =>
      .done ⟨m, u.regs 0, by simpa using b, e, at_, args, header, .of_owned own new.free, even⟩

end BtcLean.Impl.ISA.X86.WitnessStart
