import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Hash
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Loop

/-!
# The start of the loop in Core's witness count for an input on x86-64

Checked claims:

* `inputEnter`: the function enters its loop with an empty vector and the cursor
  at the start of the script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt ScriptPlaced Since changes_copy changes_frozen
  taken_part vector_empty vector_still)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s x : Word}
  {r : Nat → Word} {sig lock : List UInt8} {witness : List (List UInt8)} {flags : Script.Flags}
  {m : Memory}

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem inputEnter (host : Host p lib fs) (site : InputSite p H r flags sig lock x witness m)
    (text : BytesAt (user p) s sig m) (place : ScriptPlaced (r 7) s sig.length m)
    {t : State} (now : InputPushes p H fs r m t) :
    Leads p lib t (Reached (coreAMD64CountWitnessSigOpsBase + 422#64) fs fun q out =>
      InputWalk p H fs r sig m s sig q out ∧ q 0 = readLE out (r 4 - 176#64) 8 ∧
        q 6 = readLE m (r 7 + 28#64) 4) := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, ⟨u4, u3, u5, u14, df⟩, u13, saved, held⟩ := now
  dsimp only at at_ tls u4 u3 u5 u14 df u13 saved held
  subst at_
  obtain rfl := tls.symm
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have limit : sig.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le site.sigSmall
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have before := held.same
  have textNow := text.frozen before
  obtain ⟨shown, fixed⟩ := site.sigAt.object.user
  have size := site.sigAt.object.field before 28 4 (by decide)
  have load := site.sigAt.object.first before 8 (by decide)
  have placeAt := fun _ : Unit => place
  have savedAt := fun _ : Unit => saved
  -- The state at the end test after the prologue of the loop.
  have done (q : Nat → Word) (g : Flags) (mid : Memory)
      (stores : Changes [(r 4 - 176#64, 8), (r 4 - 136#64, 24)] heap mid)
      (cursor : readLE mid (r 4 - 176#64) 8 = s) (first : readLE mid (r 4 - 136#64) 8 = 0#64)
      (last : readLE mid (r 4 - 128#64) 8 = 0#64) (edge : readLE mid (r 4 - 120#64) 8 = 0#64)
      (regs : InputRegs r q) (q12 : q 12 = r 4 - 136#64) (q13 : q 13 = r 7) (q0 : q 0 = s)
      (q6 : q 6 = readLE m (r 7 + 28#64) 4) :
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 422#64, q, g, mid, fs⟩
        (Reached (coreAMD64CountWitnessSigOpsBase + 422#64) fs fun q out =>
          InputWalk p H fs r sig m s sig q out ∧ q 0 = readLE out (r 4 - 176#64) 8 ∧
            q 6 = readLE m (r 7 + 28#64) 4) := by
    have same := changes_frozen (p := user p) stores (by simpa using ⟨by region, by region⟩)
    have now := held.since.owned mine
    have step := Since.changes (H := H) stores
      (by simpa using ⟨taken_part now (by region), taken_part now (by region)⟩)
    have since := held.since.trans step (by simp)
      (by simpa using ⟨.inl (by region), .inl (by region)⟩)
    exact reached ⟨⟨regs, q12, q13, (savedAt ()).copied host same
      (changes_copy stores (by simpa using ⟨by region, by region⟩)),
      vector_still held.vector (changes_copy stores (by simpa using ⟨by region, by region⟩)),
      _, _, _, _, ⟨⟨vector_empty first (by x_fact) (by x_fact),
        fun x hit => absurd hit (Nat.not_lt_zero _), since.less (Nat.zero_le _),
        before.trans same⟩, cursor, textNow.frozen same, rfl, rfl, by simp⟩⟩,
      q0.trans cursor.symm, q6⟩
  clear place held
  have code' := saved.code .countWitnessSigOps
  x_run code' 422
  rcases placeAt () with ⟨at_, le, start⟩ | ⟨at_, start⟩
  · replace placeAt := fun _ : Unit => start
    clear start
    have low : (BitVec.setWidth 32 (readLE heap (r 7 + 28#64) 4)).toNat = sig.length := by
      rw [show readLE heap (r 7 + 28#64) 4 = _ from size.trans at_, narrow_ofNat,
        toNat_small32 (by omega)]
    rw [low]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    x_run code' 422
    refine done _ _ _ (by region) (by rw [← placeAt ()]; x_fact) (by x_fact) (by x_fact)
      (by x_fact) ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact)
      (by rw [← placeAt ()]; x_fact) ?_
    simpa only [↓readPut] using size
  · have low : (BitVec.setWidth 32 (readLE heap (r 7 + 28#64) 4)).toNat = sig.length + 29 := by
      rw [show readLE heap (r 7 + 28#64) 4 = _ from size.trans at_, narrow_ofNat,
        toNat_small32 (by omega)]
    have load : readLE heap (r 7) 8 = s := load.trans start
    rw [low]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 422
    refine done _ _ _ (by region) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact) ?_
    simpa only [↓readPut] using size

end BtcLean.Impl.ISA.X86.Chain
