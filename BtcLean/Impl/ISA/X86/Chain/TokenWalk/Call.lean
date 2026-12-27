import BtcLean.Impl.ISA.X86.Chain.ReadToken
import BtcLean.Impl.ISA.X86.Chain.TokenWalk.Step

/-!
  # The call of Core's script reader in a walk over a script on x86-64

  Checked claims:
  * `leads_walk`: a call of `GetScriptOp` is one step of the walk.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TokenWalk tokenData tokenData_length)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {w : Nat → Word}
  {g : Flags} {cur vec stop ptr b : Word} {c : Nat} {S : Word × Nat} {sig rest data : List UInt8}
  {m heap : Memory}

/-- One call of the reader. -/
theorem leads_walk (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image heap)
    (cover : lib.Covers (heapLibrary (native H)))
    (walk : TokenWalk (user p) H S cur vec stop sig m rest data ptr b c heap)
    (link : Canonical (readLE heap (w 4) 8)) (places : TokenPlaces p S w)
    (w7 : w 7 = cur) (w6 : w 6 = stop) (w1 : w 1 = vec)
    (taken : H.Owned m S.1 S.2) (small : sig.length ≤ largeLimit)
    (room : ∃ k, H.room m (k + sig.length)) (more : rest ≠ []) :
    Leads p lib ⟨coreAMD64GetScriptOpBase, w, g, heap, fs⟩
      (Handed H ⟨coreAMD64GetScriptOpBase, w, g, heap, fs⟩ (readRanges w b c)
        (WalkStep p H S cur vec stop sig m rest w)) := by
  have site := walk_site walk places w7 w6 w1 link taken small
  have fits : rest.length ≤ sig.length := (Nat.le_add_left _ _).trans walk.length
  have room' : ∃ k, H.room heap (k + rest.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, walk.held.since.room _ ?_⟩
    rwa [Nat.add_assoc, Nat.add_sub_cancel' fits]
  refine ((leads_readToken host code cover site room').frozen host.keep).mono ?_
  rintro t ⟨⟨back, keeps, next, d, e, gone, read⟩, same⟩
  dsimp only at keeps read same
  have length : next.length ≤ rest.length := by
    rw [read.token]
    cases parsed : Scan.read rest with
    | none => simp [tokenData, parsed]
    | some pair =>
      have := tokenData_length (t := pair.1) (rest := pair.2) parsed
      omega
  refine ⟨back, keeps, ?_, ?_⟩
  · exact ⟨_, next, d, e, by omega, walk_held walk places w1 read same⟩
  · rcases walk_step walk places w7 w1 more read same with ⟨zero, none⟩ |
      ⟨t, tail, parsed, one, opcode, rest'⟩
    · exact .inl ⟨zero, none⟩
    · have := tokenData_length parsed
      refine .inr ⟨t.opcode.toNat, tail, by omega, one, opcode, t.opcode.toNat_lt, ?_⟩
      split at rest'
      · rw [ite_eq_left (by assumption)]
        exact ⟨_, _, _, _, rest'⟩
      · rw [ite_eq_right (by assumption)]
        exact rest'

end BtcLean.Impl.ISA.X86.Chain
