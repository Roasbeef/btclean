import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Finish
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram
import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps

/-!
# The calls of Core's witness count for an input

`CountWitnessSigOps` calls `IsWitnessProgram` and `WitnessSigOps` at two places:
first for the script of the spent output, later for the script of a script hash.

Checked claims:

* `input_program`: the arguments of the first function.
* `inputItem`: the call of the second function gives the count of the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d s : Word} {program sig lock data : List UInt8} {witness : List (List UInt8)}
  {flags : Flags} {v c n cost spent : Nat} {m mid heap : Memory}

/-- The arguments of the count for a program in the frame of the function. -/
theorem input_item {w : Nat → Word} (site : InputSite p lib H r flags sig lock s witness m)
    (few : spent ≤ lock.length + 3 * sig.length)
    (held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent program b c heap)
    (small : v < 17) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 208#64)
    (w10 : w 10 = BitVec.ofNat 64 v) (w11 : w 11 = r 2 - 184#64) (w12 : w 12 = r 12) :
    ItemSite p H w v program b c witness heap := by
  have stack := site.stack
  have taken := held.since.owned site.taken
  refine ⟨w1, ?_, ?_, w10, small, ?_, w11 ▸ held.vector, ?_, w12 ▸ site.items.frozen held.same,
    site.itemSmall, ?_⟩
  · rw [w2]
    region
  · rw [w2]
    exact taken_part taken (by region)
  · rw [w11]
    region
  · rw [w2, w11]
    region
  · obtain ⟨k, all⟩ := site.room
    refine ⟨k, held.since.room _ (room_fewer (n := lock.length + 3 * sig.length - spent) ?_)⟩
    unfold inputCost at all
    rwa [show k + (witness.getLast?.getD []).length + spent +
      (lock.length + 3 * sig.length - spent) =
        k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]

/-- The arguments of the test for a program in the frame of the function. -/
theorem input_program {w : Nat → Word} {a : Word} {bytes : List UInt8}
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416))
    (taken : H.Owned heap (r 2 - 4416#64) 4416)
    (first : readLE heap (r 2 - 184#64) 8 = 0#64) (script : HeldScript p H a bytes s heap)
    (offObject : Apart (r 2 - 4400#64, 4204) (a, 32))
    (offText : Apart (r 2 - 4400#64, 4204) (s, bytes.length))
    (room : ∃ k, H.room heap (k + bytes.length)) (w1 : (w 1).toNat % 2 = 0)
    (w2 : w 2 = r 2 - 208#64) (w10 : w 10 = a) (w11 : w 11 = r 2 - 200#64)
    (w12 : w 12 = r 2 - 184#64) : ProgramSite p H w bytes s heap := by
  have low : Part (r 2 - 4400#64, 4192) (r 2 - 4400#64, 4204) := by region
  have version : Part (r 2 - 200#64, 4) (r 2 - 4400#64, 4204) := by region
  constructor
  case link => exact w1
  case room => exact room
  case first => rw [w12]; exact first
  case script => rw [w10]; exact script
  case stack => rw [w2]; region
  case stackTaken => rw [w2]; exact taken_part taken (by region)
  case version => rw [w11]; region
  case versionTaken => rw [w11]; exact taken_part taken (by region)
  case object => rw [w12]; region
  case objectTaken => rw [w12]; exact taken_part taken (by region)
  case offVersion => rw [w2, w11]; region
  case offObject => rw [w2, w12]; region
  case offScript => rw [w2, w10]; exact offObject.mono (by region)
  case offText => rw [w2]; exact offText.mono (by region)
  case versionObject => rw [w11, w12]; region
  case versionScript => rw [w11, w10]; exact offObject.mono version
  case versionText => rw [w11]; exact offText.mono version

/-- The call that counts a program, and the rest of the function. -/
theorem inputItem {w : Nat → Word} {x : Word} {post : State → Prop}
    (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (saved : InputSaved p lib cell r heap)
    (held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent program b c heap)
    (few : spent ≤ lock.length + 3 * sig.length) (small : v < 17) (w1 : w 1 = x)
    (even : x.toNat % 2 = 0) (w2 : w 2 = r 2 - 208#64) (w10 : w 10 = BitVec.ofNat 64 v)
    (w11 : w 11 = r 2 - 184#64)
    (w12 : w 12 = r 12)
    (k : ∀ q out, q 2 = r 2 - 208#64 → Keeps CoreSha.saved q w →
      q 10 = BitVec.ofNat 64 (witnessSigOps v program witness % 2 ^ 32) →
      Since H [] [(r 2 - 4416#64, 4208)] (witness.getLast?.getD []).length heap out →
      Frozen p heap out → InputSaved p lib cell r out →
      HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m
        (spent + (witness.getLast?.getD []).length) program b c out →
      Leads p lib ⟨x, q, out⟩ post) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase, w, heap⟩ post := by
  have taken := site.taken
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine leads_handed (leads_witnessSigOps saved.host saved.code saved.callees cover
    (input_item site few held small (w1 ▸ even) w2 w10 w11 w12)) keep ?_
  rintro q out top kept - ⟨step, value⟩ fixed
  rw [w2, show r 2 - 208#64 - 4208#64 = r 2 - 4416#64 by rw [BitVec.sub_sub]; rfl] at step
  rw [w1]
  have part : Part (r 2 - 4416#64, 4208) (r 2 - 4416#64, 4416) := by region
  exact k q out (top.trans w2) kept value step fixed (saved.copied fixed (keeps_copy step.keeps
    (taken_part mine (by region)) (by simpa using by region)))
    (held.after step fixed taken (by region) (by simp) (by simpa using .inl ⟨part, by region⟩))

end BtcLean.Impl.ISA.RV64.Chain
