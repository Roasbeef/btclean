import BtcLean.Impl.ISA.X86.Chain.ContextBlock.PushGrown

/-!
  # The bytes of the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `digits`: the loop appends the bytes of a number, lowest byte first.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (room_fewer)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script.ScriptNum (magnitudeBytes)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n cap : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The loop over the bytes of a number. -/
theorem digits (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (space : ∃ j, H.room m (j + 5)) (k : Nat)
    (some : k ≠ 0) (small : k < 2 ^ 64) (few : bytes.length + (magnitudeBytes k).length ≤ 5)
    (now : Numeral p H n r m bytes b cap u heap) (u1 : u 1 = b + BitVec.ofNat 64 bytes.length)
    (u13 : u 13 = BitVec.ofNat 64 k) (u15 : u 15 = b + BitVec.ofNat 64 cap)
    (next : ∀ u g heap b cap, Numeral p H n r m (bytes ++ magnitudeBytes k) b cap u heap →
      u 1 = b + BitVec.ofNat 64 (bytes ++ magnitudeBytes k).length → u 13 = 0#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1991#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u, g, heap, fs⟩ post := by
  induction k using Nat.strong_induction_on generalizing u g heap b cap bytes with
  | _ k ih =>
  have split := Script.ScriptNum.magnitudeBytes_of_ne_zero some
  rw [split] at few next
  rw [List.length_cons] at few
  obtain ⟨j, space'⟩ := space
  have one : ∃ j, H.room m (j + (bytes.length + 1)) := ⟨j, room_fewer (n := 4 - bytes.length) (by
    rwa [show j + (bytes.length + 1) + (4 - bytes.length) = j + 5 from by omega])⟩
  refine pushByte host heaps stack stackTaken one now (by omega) u1 u13 u15
    fun u g heap b cap now u1 u13 => nextByte now stack u13 small
      (fun u' g zero now same u13 => ?_) fun u' g more now same u13 u15 => ?_
  · refine next u' g heap b cap ?_ ?_ u13
    · rwa [zero, Script.ScriptNum.magnitudeBytes_zero]
    · rw [zero, Script.ScriptNum.magnitudeBytes_zero, same, u1, List.length_append]
      rfl
  · refine ih (k / 256) (by omega) more (by omega) (by simp; omega) now
      (by rw [same, u1, List.length_append]; rfl) u13 u15 fun u g heap b cap now u1 u13 =>
        next u g heap b cap ?_ ?_ u13
    · rwa [List.append_assoc] at now
    · rwa [List.append_assoc] at u1

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
