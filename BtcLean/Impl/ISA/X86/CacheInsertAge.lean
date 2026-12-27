import BtcLean.Impl.ISA.X86.CacheInsertHeld

/-!
  # The insertion into Core's signature cache ages the table on x86-64

  Checked claims:
  * The call to the code that ages the table returns to the insertion.
  * The current entry and the entries of the table keep their values.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables
open Core (CacheImports CacheTable)
open ShaReply (argument)
open StackBlock (Within spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m : Memory} {r q : Nat → Word} {f : Flags} {P : List UInt8 → Prop}

/-- The call to the code that ages the table. -/
theorem aged (h : At p sp fs T I guard back base r 76#64 ⟨here + 76#64, q, f, m, fs⟩)
    (object : q 7 = T.place + 208#64) (held : Kept T P sp m) :
    CheckedArrives p ⟨CacheAging.here, put q 4 (sp - 8), f, storeLE 8 m (sp - 8) (here + 76#64),
      fs⟩ (fun u => At p sp fs T I guard back base r 76#64 u ∧ Kept T P sp u.mem) := by
  obtain ⟨s, d⟩ : ∃ s, s = sp + 18446744073709551584#64 := ⟨_, rfl⟩
  have e24 : sp - 8 = s + 24#64 := by rw [d]; bv_decide
  have e32 : s + 32#64 = sp := by rw [d]; bv_decide
  have low : sp - 8 = sp + 18446744073709551608#64 := BitVec.sub_eq_add_neg ..
  have first : Changes (spots sp [(18446744073709551608#64, 8)]) m
      (storeLE 8 m (sp - 8) (here + 76#64)) := by
    rw [low]
    exact storeLE_changes (a := sp + 18446744073709551608#64)
  have w := (h.body.world.within first (by decide)).nested (y := CacheAging.frame.zone)
    (d := 18446744073709551584#64) (by decide) (by decide)
  rw [← d] at w
  refine ArrivesWith.mono (mode := some p) (CacheAging.age (f := f) (back := here + 76#64) w e24
    object ?_ h.body.site.direction (by decide)) fun u done => ?_
  · rw [← e24]
    exact Scan.read_eight ..
  obtain ⟨site, keep⟩ := done
  have site' : CallSite sp fs u.regs (here + 76#64) u :=
    ⟨site.pc, site.top.trans e32, fun _ _ => rfl, site.tls, site.direction⟩
  have wide : Changes (spots sp [(18446744073709551584#64, 32)] ++ CacheAging.touched T) m
      u.mem := by
    refine .trans (first.parts fun x mem => ?_) (keep.parts fun x mem => ?_)
    · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.mem_singleton.mp inside
      exact ⟨(sp + 18446744073709551584#64, 32), by simp [spots], .offsets (by decide)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
        obtain rfl := List.mem_singleton.mp inside
        refine ⟨(sp + 18446744073709551584#64, 32), by simp [spots], ?_⟩
        rw [← d]
        simpa using Part.refl (r := (s, 32))
      · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  refine ⟨⟨h.body.next (fun _ mem => mem) site' wide (by decide) CacheAging.touched_moving,
    ?_⟩, held.after h.body.world wide (by decide) (by simp [side]) (by decide)⟩
  exact ((site.kept 3 (by decide)).trans rfl).trans h.object

end BtcLean.Impl.ISA.X86.CacheInsert
