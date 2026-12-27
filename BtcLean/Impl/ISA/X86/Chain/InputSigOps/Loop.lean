import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Regs
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Saved
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SizeWords

/-!
# The end test in the loop of Core's witness count for an input on x86-64

The compiler has put the reader of `GetSigOpCount` into `CountWitnessSigOps`. The
loop goes from token to token of the script of the input. It computes the end of
the script again for each token.

Checked claims:

* `inputTest`: the loop ends when no byte is left.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector ScriptPlaced TokenWalk walk_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s x : Word}
  {r u : Nat → Word} {g : Flags} {sig lock rest : List UInt8} {witness : List (List UInt8)}
  {flags : Script.Flags} {m heap : Memory}

/-- The function is in the loop with the bytes `rest` in front of it. The script
of the input has its bytes at `s`. -/
structure InputWalk (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (sig : List UInt8) (m : Memory) (s : Word) (rest : List UInt8) (u : Nat → Word)
    (heap : Memory) : Prop extends InputRegs r u where
  /-- The vector for the pushed data. -/
  u12 : u 12 = r 4 - 136#64
  /-- The script of the input. -/
  u13 : u 13 = r 7
  /-- The frame. -/
  saved : InputSaved p fs r m heap
  /-- The vector for the program has no block yet. -/
  empty : ByteVector (user p) H (r 4 - 168#64) [] 0#64 0 heap
  /-- The rest of the script and the data of the latest push. -/
  walk : ∃ data ptr b c, TokenWalk (user p) H (r 4 - 4392#64, 4392) (r 4 - 176#64)
    (r 4 - 136#64) (s + BitVec.ofNat 64 sig.length) sig m rest data ptr b c heap

set_option maxRecDepth 65536 in
/-- The test of the loop. -/
theorem inputTest (host : Host p lib fs) (site : InputSite p H r flags sig lock x witness m)
    (place : ScriptPlaced (r 7) s sig.length m) (now : InputWalk p H fs r sig m s rest u heap)
    (u0 : u 0 = readLE heap (r 4 - 176#64) 8) (u6 : u 6 = readLE m (r 7 + 28#64) 4)
    {post : State → Prop}
    (ends : rest = [] → ∀ q g, InputWalk p H fs r sig m s [] q heap →
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 442#64, q, g, heap, fs⟩ post)
    (more : rest ≠ [] → ∀ q g, InputWalk p H fs r sig m s rest q heap →
      q 6 = s + BitVec.ofNat 64 sig.length →
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 392#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 422#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨u4, u3, u5, u14, df⟩, u12, u13, saved, empty, data, ptr, b, c, walk⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have small := site.sigAt.small
  obtain ⟨shown, fixed⟩ := site.sigAt.object.user
  have load := site.sigAt.object.first walk.held.same 8 (by decide)
  rw [walk.cursor] at u0
  have stop := walk.stop
  have none := walk_empty walk.text.room
  have code' := saved.code .countWitnessSigOps
  have state (q : Nat → Word) (q4 : q 4 = u 4) (q3 : q 3 = u 3) (q5 : q 5 = u 5)
      (q14 : q 14 = u 14) (q12 : q 12 = u 12) (q13 : q 13 = u 13) (df : Forward q) :
      InputWalk p H fs r sig m s rest q heap :=
    ⟨⟨q4.trans u4, q3.trans u3, q5.trans u5, q14.trans u14, df⟩, q12.trans u12, q13.trans u13,
      saved, empty, _, _, _, _, walk⟩
  replace empty := fun _ : Unit => empty
  rcases place with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · rw [size] at u6
    x_run code' 392 442
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    x_run code' 392 442
    rw [stop]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · obtain rfl := none.mp yes
      exact ends rfl _ _ (state _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact))
    · exact more (fun eq => no (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact)) stop.symm
  · rw [size] at u6
    rw [start] at load
    x_run code' 392 442
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 392 442
    rw [block_size small, BitVec.add_comm _ s, stop]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact more (fun eq => Nat.not_le.mpr yes (none.mpr eq)) _ _ (state _ (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)) stop.symm
    · obtain rfl := none.mp (Nat.not_lt.mp no)
      exact ends rfl _ _ (state _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact))

end BtcLean.Impl.ISA.X86.Chain
