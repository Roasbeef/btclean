import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Finish
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Two
import BtcLean.Impl.ISA.X86.Chain.MallocCalls
import BtcLean.Impl.ISA.X86.Chain.NarrowRun
import BtcLean.Impl.ISA.X86.Chain.SizeWords

/-!
# The cleanup of Core's witness count for an input on x86-64

The machine code has two copies of the cleanup: one for a last push that is a
witness program and one for any other push.

Checked claims:

* `inputScript`, `inputData`: the cleanup with a count.
* `inputDropped`, `inputZero`: the cleanup without a program. The count is 0.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {g : Flags} {b b' d : Word} {c c' n spent : Nat}
  {lock sig program data : List UInt8} {witness : List (List UInt8)} {flags : Script.Flags}
  {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function has a count and frees the script. -/
theorem inputScript (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (small : data.length < 2 ^ 30)
    (now : InputHeld p H fs r m spent program data b' c' b c d heap) (u4 : u 4 = r 4 - 184#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 620#64, u, g, heap, fs⟩
      (Reached (coreAMD64CountWitnessSigOpsBase + 630#64) fs fun q out => q 4 = r 4 - 184#64 ∧
        Forward q ∧ q 3 = u 0 ∧ InputTwo p H fs r m spent program data b' c' b c out) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have size := now.size
  have code' := now.saved.code .countWitnessSigOps
  rcases now.push.place.place with ⟨le, _⟩ | ⟨long, valid, ptr, _⟩
  · rw [ite_eq_left le] at size
    replace now := fun _ : Unit => now
    x_run code' 630
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    exact reached ⟨by x_fact, by x_fact, by x_fact, (now ()).two⟩
  · rw [ite_eq_right (by omega)] at size
    replace now := fun _ : Unit => now
    x_run code' 630
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 630
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555683#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have now := (now ()).below host stack taken stores (by region)
    clear stores ptr
    obtain ⟨_, _, _, live, _⟩ := now.push.place.place.resolve_left fun h => absurd h.1 (by omega)
    have code := now.saved.code
    replace now := fun _ : Unit => now
    x_heap (leads_free (H := H) (n := data.length) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547328#64 = r 4 - 4288#64 by bv_omega] at release
    have now := (now ()).freed host taken long release same
    have code' := now.saved.code .countWitnessSigOps
    replace now := fun _ : Unit => now
    x_run code' 630
    exact reached ⟨by x_fact, by x_fact, by x_fact, now ()⟩

set_option maxRecDepth 65536 in
/-- The function has no program and frees the script. -/
theorem inputDropped (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (small : data.length < 2 ^ 30)
    (now : InputHeld p H fs r m spent program data b' c' b c d heap) (u4 : u 4 = r 4 - 184#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 688#64, u, g, heap, fs⟩
      (Reached (coreAMD64CountWitnessSigOpsBase + 695#64) fs fun q out => q 4 = r 4 - 184#64 ∧
        Forward q ∧ InputTwo p H fs r m spent program data b' c' b c out) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have size := now.size
  have code' := now.saved.code .countWitnessSigOps
  rcases now.push.place.place with ⟨le, _⟩ | ⟨long, valid, ptr, _⟩
  · rw [ite_eq_left le] at size
    replace now := fun _ : Unit => now
    x_run code' 695
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    exact reached ⟨by x_fact, by x_fact, (now ()).two⟩
  · rw [ite_eq_right (by omega)] at size
    replace now := fun _ : Unit => now
    x_run code' 695
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 695
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555695#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have now := (now ()).below host stack taken stores (by region)
    clear stores ptr
    obtain ⟨_, _, _, live, _⟩ := now.push.place.place.resolve_left fun h => absurd h.1 (by omega)
    have code := now.saved.code
    replace now := fun _ : Unit => now
    x_heap (leads_free (H := H) (n := data.length) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547328#64 = r 4 - 4288#64 by bv_omega] at release
    have now := (now ()).freed host taken long release same
    have code' := now.saved.code .countWitnessSigOps
    replace now := fun _ : Unit => now
    x_run code' 695
    exact reached ⟨by x_fact, by x_fact, now ()⟩

set_option maxRecDepth 65536 in
/-- The function has a count and frees the pushed data. -/
theorem inputData (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m)
    (now : InputTwo p H fs r m spent program data b' c' b c heap) (u4 : u 4 = r 4 - 184#64)
    (df : Forward u) (u3 : u 3 = BitVec.ofNat 64 (n % 2 ^ 32)) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 630#64, u, g, heap, fs⟩
      (InputCounted p H fs r m n spent) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have first := now.pushed.vector.first
  have edge := now.pushed.vector.edge
  have code' := now.saved.code .countWitnessSigOps
  replace now := fun _ : Unit => now
  x_run code' 159
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact .done ⟨rfl, rfl, by x_fact, by x_fact, by x_fact, (now ()).saved, _, _, _, (now ()).held⟩
  · x_run code' 159
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555601#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have now := (now ()).below host stack mine stores (by region)
    clear stores first edge
    obtain ⟨pos, nonzero, live⟩ := now.pushed.vector.live.resolve_left fun h => some h.2
    have limit : c < 2 ^ 64 := now.pushed.vector.small.trans_lt (by decide)
    have code := now.saved.code
    replace now := fun _ : Unit => now
    x_heap (leads_delete (H := H) (n := c) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547328#64 = r 4 - 4288#64 by bv_omega] at release
    obtain ⟨saved, held⟩ := (now ()).freed host taken pos release same
    have code' := saved.code .countWitnessSigOps
    x_run code' 159
    exact .done ⟨rfl, rfl, by x_fact, by x_fact, by x_fact, saved, _, _, _, held⟩

set_option maxRecDepth 65536 in
/-- The function has no program and frees the pushed data. -/
theorem inputZero (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m)
    (now : InputTwo p H fs r m spent program data b' c' b c heap) (u4 : u 4 = r 4 - 184#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 695#64, u, g, heap, fs⟩
      (InputCounted p H fs r m 0 spent) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have first := now.pushed.vector.first
  have edge := now.pushed.vector.edge
  have code' := now.saved.code .countWitnessSigOps
  replace now := fun _ : Unit => now
  x_run code' 159
  refine leads_branch (fun null => ?_) fun some => ?_
  · x_run code' 159
    exact .done ⟨rfl, rfl, by x_fact, by x_fact, by x_fact; rfl, (now ()).saved, _, _, _,
      (now ()).held⟩
  · x_run code' 159
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
      readLE mid (r 4 - 192#64) 8 = 8555668#64) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨stores, ret⟩
    have now := (now ()).below host stack mine stores (by region)
    clear stores first edge
    obtain ⟨pos, nonzero, live⟩ := now.pushed.vector.live.resolve_left fun h => some h.2
    have limit : c < 2 ^ 64 := now.pushed.vector.small.trans_lt (by decide)
    have code := now.saved.code
    replace now := fun _ : Unit => now
    x_heap (leads_delete (H := H) (n := c) cover) with w fin same keeps release
    rw [show r 4 + 18446744073709547328#64 = r 4 - 4288#64 by bv_omega] at release
    obtain ⟨saved, held⟩ := (now ()).freed host taken pos release same
    have code' := saved.code .countWitnessSigOps
    x_run code' 159
    exact .done ⟨rfl, rfl, by x_fact, by x_fact, by x_fact; rfl, saved, _, _, _, held⟩

end BtcLean.Impl.ISA.X86.Chain
