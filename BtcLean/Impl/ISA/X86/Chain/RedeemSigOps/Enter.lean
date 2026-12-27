import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Enter
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Loop

/-!
# The way into the walk in Core's count for a redeem script on x86-64

Checked claims:

* `redeemEnter`: the function reaches the loop with the whole script of the
  input in front of it and with an empty vector.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt ScriptPlaced Since changes_copy changes_frozen
  changes_parts taken_part vector_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {g : Flags} {lock sig : List UInt8} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem redeemEnter (host : Host p lib fs) (site : RedeemSite p H r lock sig m)
    (frame : ItemFrame p fs r m heap) (old : Changes [(r 4 - 4328#64, 4328)] m heap)
    (u4 : u 4 = r 4 - 120#64) (u3 : u 3 = r 6) (df : Forward u) (kept : Keeps [13, 14, 15] u r)
    (text : BytesAt (user p) s sig m) (place : ScriptPlaced (r 6) s sig.length m) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 47#64, u, g, heap, fs⟩
      (Reached (coreAMD64RedeemSigOpCountBase + 152#64) fs fun q out =>
        RedeemWalk p H fs r sig m s sig q out ∧ q 0 = readLE out (r 4 - 112#64) 8 ∧
          q 6 = readLE m (r 6 + 28#64) 4) := by
  have ⟨link, _, stack, top, taken, lockAt, sigAt, small, room⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have limit : sig.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
  have before := changes_frozen (p := user p) old (by simpa using stack.write)
  have more : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
  have mine := taken_part taken more
  have textNow := text.frozen before
  obtain ⟨shown, fixed⟩ := sigAt.object.user
  have size := sigAt.object.field before 28 4 (by decide)
  have load := sigAt.object.first before 8 (by decide)
  have oldAt := fun _ : Unit => old
  have placeAt := fun _ : Unit => place
  -- The state at the end test after the prologue of the loop.
  have ready (mid : Memory) (q : Nat → Word) (stores : Changes [(r 4 - 112#64, 32)] heap mid)
      (cursor : readLE mid (r 4 - 112#64) 8 = s) (first : readLE mid (r 4 - 104#64) 8 = 0#64)
      (last : readLE mid (r 4 - 96#64) 8 = 0#64) (edge : readLE mid (r 4 - 88#64) 8 = 0#64)
      (regs : RedeemRegs r q) : RedeemWalk p H fs r sig m s sig q mid := by
    have same := changes_frozen (p := user p) stores (by simpa using by region)
    have all : Changes [(r 4 - 4328#64, 4328)] m mid :=
      (oldAt ()).trans (changes_parts stores (by simpa using by region))
    exact ⟨regs, frame.copied host same (changes_copy stores (by simpa using by region)),
      _, _, _, _, ⟨⟨vector_empty first (by x_fact) (by x_fact), fun x hit =>
        absurd hit (Nat.not_lt_zero _), (Since.changes all (by simpa using mine)).less
          (Nat.zero_le _), before.trans same⟩, cursor, textNow.frozen same, rfl, rfl, by simp⟩⟩
  clear old place
  have code' := frame.code .redeemSigOpCount
  x_run code' 152
  have done (q : Nat → Word) (g : Flags) (mid : Memory)
      (stores : Changes [(r 4 - 112#64, 32)] heap mid) (cursor : readLE mid (r 4 - 112#64) 8 = s)
      (first : readLE mid (r 4 - 104#64) 8 = 0#64) (last : readLE mid (r 4 - 96#64) 8 = 0#64)
      (edge : readLE mid (r 4 - 88#64) 8 = 0#64) (regs : RedeemRegs r q) (q0 : q 0 = s)
      (q6 : q 6 = readLE m (r 6 + 28#64) 4) :
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 152#64, q, g, mid, fs⟩
        (Reached (coreAMD64RedeemSigOpCountBase + 152#64) fs fun q out =>
          RedeemWalk p H fs r sig m s sig q out ∧ q 0 = readLE out (r 4 - 112#64) 8 ∧
            q 6 = readLE m (r 6 + 28#64) 4) :=
    reached ⟨ready mid q stores cursor first last edge regs, q0.trans cursor.symm, q6⟩
  rcases placeAt () with ⟨at_, le, start⟩ | ⟨at_, start⟩
  · replace placeAt := fun _ : Unit => start
    clear start
    have low : (BitVec.setWidth 32 (readLE heap (r 6 + 28#64) 4)).toNat = sig.length := by
      rw [show readLE heap (r 6 + 28#64) 4 = _ from size.trans at_, narrow_ofNat,
        toNat_small32 (by omega)]
    rw [low]
    refine leads_branch (fun yes => absurd le (by omega)) fun _ => ?_
    x_run code' 152
    refine done _ _ _ (by region) (by rw [← placeAt ()]; x_fact) (by x_fact) (by x_fact)
      (by x_fact) ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
      (by rw [← placeAt ()]; x_fact) ?_
    simpa only [↓readPut] using size
  · have low : (BitVec.setWidth 32 (readLE heap (r 6 + 28#64) 4)).toNat = sig.length + 29 := by
      rw [show readLE heap (r 6 + 28#64) 4 = _ from size.trans at_, narrow_ofNat,
        toNat_small32 (by omega)]
    have load : readLE heap (r 6) 8 = s := load.trans start
    rw [low]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 152
    refine done _ _ _ (by region) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩ (by x_fact) ?_
    simpa only [↓readPut] using size

end BtcLean.Impl.ISA.X86.Chain
