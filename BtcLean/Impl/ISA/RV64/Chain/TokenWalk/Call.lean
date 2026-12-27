import BtcLean.Impl.ISA.RV64.Chain.ReadToken
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk.Step

/-!
  # The call of Core's script reader in a walk over a script

  Checked claims:
  * `leads_walk`: a call of `GetScriptOp` is one step of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {w : Nat → Word}
  {cur vec stop ptr b cell : Word} {c : Nat} {S : Word × Nat} {sig rest data : List UInt8}
  {m heap : Memory}

/-- One call of the reader. -/
theorem leads_walk (host : Host p lib cell heap) (code : Linked p CoreBlockRV64.image heap)
    (cover : lib.Covers (heapLibrary H))
    (walk : TokenWalk p H S cur vec stop sig m rest data ptr b c heap)
    (places : TokenPlaces p S w) (w10 : w 10 = cur) (w11 : w 11 = stop) (w13 : w 13 = vec)
    (taken : H.Owned m S.1 S.2) (small : sig.length ≤ largeLimit)
    (room : ∃ k, H.room m (k + sig.length)) (more : rest ≠ []) :
    Leads p lib ⟨coreRV64GetScriptOpBase, w, heap⟩
      (TokenStep p H S cur vec stop sig m rest w heap) := by
  have site := walk.site places w10 w11 w13 taken small
  have fits : rest.length ≤ sig.length := (Nat.le_add_left _ _).trans walk.length
  have room' : ∃ k, H.room heap (k + rest.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, walk.held.since.room _ ?_⟩
    rwa [Nat.add_assoc, Nat.add_sub_cancel' fits]
  refine ((leads_readToken host code cover site room').frozen host.keep).mono ?_
  rintro ⟨pc, q, out⟩ ⟨⟨⟨pc', top, kept⟩, keeps, next, d, e, gone, read⟩, same⟩
  dsimp only at pc' top kept keeps read same
  have length : next.length ≤ rest.length := by
    rw [read.token]
    cases parsed : Scan.read rest with
    | none => simp [tokenData, parsed]
    | some pair =>
      have := tokenData_length (t := pair.1) (rest := pair.2) parsed
      omega
  have mine := walk.held.since.owned (a := S.1) (n := S.2) taken
  refine ⟨pc', top, kept, same, fun a k part one two three four => ?_, ?_, ?_⟩
  · refine keeps_copy keeps (taken_part mine part) ?_
    simp only [readRanges, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨one, two, three, (walk.held.away (a := S.1) (k := S.2) taken).mono_right part, four⟩
  · exact ⟨_, next, d, e, by omega, walk.held_after places w13 read same⟩
  · rcases walk.step places w10 w13 more read same with ⟨zero, none⟩ |
      ⟨t, tail, parsed, one, opcode, rest'⟩
    · exact .inl ⟨zero, none⟩
    · have := tokenData_length parsed
      refine .inr ⟨t.opcode.toNat, tail, by omega, one, opcode, t.opcode.toNat_lt, ?_⟩
      split at rest'
      · rw [ite_eq_left (by assumption)]
        exact ⟨_, _, _, _, rest'⟩
      · rw [ite_eq_right (by assumption)]
        exact rest'

end BtcLean.Impl.ISA.RV64.Chain
