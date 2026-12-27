import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Saved
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps

/-!
# The calls of Core's witness count for an input on x86-64

`CountWitnessSigOps` calls `IsWitnessProgram` and `WitnessSigOps` at two places:
first for the script of the spent output, later for the script of a script hash.

Checked claims:

* `input_program`: the arguments of the first function.
* `input_item`: the arguments of the second one.
* `inputProgram`: the call of the first function finds a program or none.
* `inputItem`: the call of the second one gives the count of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector HeldScript HeldVector Since Unused inputCost
  keeps_copy room_fewer taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (witnessProgram? witnessSigOps)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {r w : Nat → Word}
  {a b fs s x : Word} {g : Flags} {program sig lock bytes : List UInt8}
  {witness : List (List UInt8)} {flags : Script.Flags} {v c spent : Nat} {m heap : Memory}
  {post : State → Prop}

/-- The arguments of the count for a program in the frame of the function. -/
theorem input_item (site : InputSite p H r flags sig lock s witness m)
    (few : spent ≤ lock.length + 3 * sig.length)
    (held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent program b c heap)
    (small : v < 17) (link : Canonical (readLE heap (w 4) 8)) (df : Forward w)
    (w4 : w 4 = r 4 - 192#64) (w7 : (w 7).setWidth 32 = BitVec.ofNat 32 v)
    (w6 : w 6 = r 4 - 168#64) (w2 : w 2 = r 2) :
    ItemSite p H w v program b c witness heap := by
  have stack := site.stack
  have taken := held.since.owned site.taken
  constructor
  case link => exact link
  case df => exact df
  case stack => rw [w4]; region
  case top => rw [w4]; region
  case taken => rw [w4]; exact taken_part taken (by region)
  case version => exact w7
  case few => exact small
  case object => rw [w6]; region
  case vector => rw [w6]; exact held.vector
  case off => rw [w4, w6]; region
  case items => rw [w2]; exact site.items.frozen held.same
  case small => exact site.itemSmall
  case room =>
    obtain ⟨k, all⟩ := site.room
    refine ⟨k, held.since.room _ (room_fewer (n := lock.length + 3 * sig.length - spent) ?_)⟩
    unfold inputCost at all
    rwa [show k + (witness.getLast?.getD []).length + spent +
      (lock.length + 3 * sig.length - spent) =
        k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]

/-- The arguments of the test for a program in the frame of the function. -/
theorem input_program (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (taken : H.Owned heap (r 4 - 4392#64) 4400)
    (first : readLE heap (r 4 - 168#64) 8 = 0#64) (script : HeldScript (user p) H a bytes s heap)
    (offObject : Apart (r 4 - 4392#64, 4248) (a, 32))
    (offText : Apart (r 4 - 4392#64, 4248) (s, bytes.length))
    (room : ∃ k, H.room heap (k + bytes.length)) (link : Canonical (readLE heap (w 4) 8))
    (df : Forward w) (w4 : w 4 = r 4 - 192#64) (w7 : w 7 = a) (w6 : w 6 = r 4 - 184#64)
    (w2 : w 2 = r 4 - 168#64) : ProgramSite p H w bytes s heap := by
  have low : Part (r 4 - 192#64 - 4184#64, 4192) (r 4 - 4392#64, 4248) := by region
  have version : Part (r 4 - 184#64, 4) (r 4 - 4392#64, 4248) := by region
  constructor
  case link => exact link
  case df => exact df
  case room => exact room
  case first => rw [w2]; exact first
  case script => rw [w7]; exact script
  case stack => rw [w4]; region
  case top => rw [w4]; region
  case stackTaken => rw [w4]; exact taken_part taken (by region)
  case version => rw [w6]; region
  case versionTaken => rw [w6]; exact taken_part taken (by region)
  case object => rw [w2]; region
  case objectTaken => rw [w2]; exact taken_part taken (by region)
  case offVersion => rw [w4, w6]; region
  case offObject => rw [w4, w2]; region
  case offScript => rw [w4, w7]; exact offObject.mono low
  case offText => rw [w4]; exact offText.mono low
  case versionObject => rw [w6, w2]; region
  case versionScript => rw [w6, w7]; exact offObject.mono version
  case versionText => rw [w6]; exact offText.mono version

/-- The bytes that `IsWitnessProgram` may change in the frame of the function. -/
def inputRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 184#64, 4), (r 4 - 168#64, 24), (r 4 - 4376#64, 4184)]

/-- The answer of `IsWitnessProgram` in the frame of the function. -/
def InputAnswer (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (bytes : List UInt8)
    (heap : Memory) (q : Nat → Word) (out : Memory) : Prop :=
  (witnessProgram? bytes = none ∧ q 0 = 0#64 ∧ Changes [(r 4 - 4376#64, 4184)] heap out) ∨
    ∃ v program b c, witnessProgram? bytes = some (v, program) ∧ q 0 = 1#64 ∧
      readLE out (r 4 - 184#64) 4 = BitVec.ofNat 64 v ∧
        ByteVector (user p) H (r 4 - 168#64) program b c out ∧ Unused H heap (b, c) ∧
          Since H [] (inputRanges r) bytes.length heap out

/-- The call that looks for a program, and the rest of the function. -/
theorem inputProgram (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreConnectAMD64.image heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (taken : H.Owned heap (r 4 - 4392#64) 4400)
    (first : readLE heap (r 4 - 168#64) 8 = 0#64) (script : HeldScript (user p) H a bytes s heap)
    (offObject : Apart (r 4 - 4392#64, 4248) (a, 32))
    (offText : Apart (r 4 - 4392#64, 4248) (s, bytes.length))
    (room : ∃ k, H.room heap (k + bytes.length)) (ret : readLE heap (r 4 - 192#64) 8 = x)
    (link : Canonical x) (df : Forward w) (w4 : w 4 = r 4 - 192#64) (w7 : w 7 = a)
    (w6 : w 6 = r 4 - 184#64) (w2 : w 2 = r 4 - 168#64)
    (k : ∀ q g out, q 4 = r 4 - 184#64 → Keeps saved q w → Forward q → Frozen (user p) heap out →
      InputAnswer p H r bytes heap q out → Leads p lib ⟨x, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64IsWitnessProgramBase, w, g, heap, fs⟩ post := by
  have call : ProgramSite p H w bytes s heap :=
    input_program stack taken first script offObject offText room (by rwa [w4, ret]) df w4 w7 w6 w2
  refine leads_handed (leads_isWitnessProgram host code cover call) host.keep ?_
  intro q g out top kept df _ back same
  rw [w4, ret]
  refine k q g out (by x_fact) kept df same ?_
  unfold programRanges at back
  rwa [w4, w6, w2, show r 4 - 192#64 - 4184#64 = r 4 - 4376#64 by rw [BitVec.sub_sub]; rfl] at back

/-- The call that counts a program, and the rest of the function. -/
theorem inputItem (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (saved : InputSaved p fs r m heap)
    (held : HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m spent program b c heap)
    (few : spent ≤ lock.length + 3 * sig.length) (small : v < 17)
    (ret : readLE heap (r 4 - 192#64) 8 = x) (link : Canonical x) (df : Forward w)
    (w4 : w 4 = r 4 - 192#64) (w7 : (w 7).setWidth 32 = BitVec.ofNat 32 v)
    (w6 : w 6 = r 4 - 168#64) (w2 : w 2 = r 2)
    (k : ∀ q g out, q 4 = r 4 - 184#64 → Keeps Wide.saved q w → Forward q →
      q 0 = BitVec.ofNat 64 (witnessSigOps v program witness % 2 ^ 32) →
      Since H [] [(r 4 - 4392#64, 4200)] (witness.getLast?.getD []).length heap out →
      Frozen (user p) heap out → InputSaved p fs r m out →
      HeldVector (user p) H (r 4 - 4392#64, 4392) (r 4 - 168#64) m
        (spent + (witness.getLast?.getD []).length) program b c out →
      Leads p lib ⟨x, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase, w, g, heap, fs⟩ post := by
  have stack := site.stack
  have taken := site.taken
  have mine := held.since.owned taken
  have mine' : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  refine leads_handed (leads_witnessSigOps host saved.code saved.callees cover
    (input_item site few held small (by rwa [w4, ret]) df w4 w7 w6 w2)) host.keep ?_
  rintro q g out top kept df - ⟨step, value⟩ same
  rw [w4, show r 4 - 192#64 - 4200#64 = r 4 - 4392#64 by bv_omega] at step
  rw [w4, ret]
  have part : Part (r 4 - 4392#64, 4200) (r 4 - 4392#64, 4392) := by region
  exact k q g out (by x_fact) kept df value step same
    (saved.gone host same step (taken_part mine (by region)) (by simpa using by region))
    (held.after step same mine' (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩))

end BtcLean.Impl.ISA.X86.Chain
