import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.X86.LegacyHashScan

/-!
  # Reading one opcode in x86-64 SignatureHash

  Both loops of the legacy serializer call GetScriptOp in the same way.
  The iterator and the opcode are locals of SignatureHash.

  Checked claims:
  * The call returns the reference token at the cursor.
  * It changes only these two locals and the stack below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreAMD64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open WitnessHash
open CheckSig (Linked)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script data back : Word} {m base : Memory}
  {G : Nat → Word} {u : State} {code : List UInt8} {pos : Nat}

/-- The locals that both loops change, and the stack below the frame. -/
def scanning : List (Word × Nat) :=
  [below, (8#64, 8), (56#64, 8), (156#64, 4), (168#64, 8)]

/-- The changes of one call. -/
def readingSpots : List (Word × Nat) := [below, (156#64, 4), (168#64, 8)]

/-- The rest of the script behind the cursor. -/
theorem piece_bytes (obj : Script p sp m script data code) (inside : pos ≤ code.length) :
    ShaReply.argument m (data + word pos) (word (code.drop pos).length) = code.drop pos := by
  have small := obj.small
  have part := slice_part obj.bytes (q := pos) (n := code.length - pos) (by omega)
    (by omega)
  rw [List.length_drop, part]
  exact List.take_of_length_le (by rw [List.length_drop])

/-- One call of GetScriptOp from SignatureHash. -/
theorem readStep (linked : Linked p m) (env : Env p sp m) (tls : Foreign p sp (fs + 40#64) 8)
    (obj : Script p sp m script data code) (inside : pos ≤ code.length)
    (cursor : readLE m (sp + 168#64) 8 = data + word pos)
    (call : Calling sp fs G m coreAMD64GetOpBase (here + back) u) (df : u.directionFlag = false)
    (user : (here + back).toNat < 2 ^ 47)
    (iter : u.regs 7 = sp + 168#64) (dst : u.regs 2 = sp + 156#64) (null : u.regs 1 = 0)
    (stop : u.regs 6 = data + word code.length)
    {os : List (Word × Nat)} (before : Changes (spots sp os) base m)
    (sub : ∀ q ∈ readingSpots, q ∈ os) :
    ∃ v, CheckedTrace p u v ∧ Point sp fs base (spots sp os) G back v ∧
      Changes (spots sp readingSpots) m v.mem ∧
      Core.ReadResult (code.drop pos) (data + word pos) (readLE v.mem (sp + 168#64) 8)
        (readLE v.mem (sp + 156#64) 4) (v.regs 0) := by
  have room := Env.stackRoom env
  have low : sp - BitVec.ofNat 64 4104 = sp + below.1 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have small := obj.small
  have len : (code.drop pos).length = code.length - pos := List.length_drop
  have push : Changes (spots sp [(18446744073709551608#64, 8)]) m u.mem := by
    rw [call.mem, link_eq]
    exact spotStore (r := (18446744073709551608#64, 8)) (by simp) (by decide) _ _
  have obj1 := obj.after push (by decide)
  have linked1 : Linked p u.mem := linked.changes push fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact env.store 18446744073709551608#64 8 (by decide)
  have cut := obj1.payload.field pos (code.length - pos) (by omega)
  obtain ⟨v, path, site, keep, result⟩ := CheckSig.readTokenAt (it := 168#64) (op := 156#64)
    (size := 792) (depth := 4104) (bytes := code.drop pos) (ptr := data + word pos)
    (by decide) linked1 call df user room tls.1 (by rw [low]; exact tls.2) iter dst null
    (by rw [stop, len, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' inside])
    ((push.read (clearSpot sp _ _ (by decide))).trans cursor)
    (by rw [low, len]; exact cut.2) (by rw [len]; exact cut.1) (by omega) (piece_bytes obj1 inside)
  have all : Changes (spots sp readingSpots) m v.mem :=
    (StackBlock.spots_cover push (by decide)).trans (StackBlock.spots_cover keep (by decide))
  exact ⟨v, path, ⟨site.pc, site.top, fun j mem => site.kept j mem, site.tls, site.direction,
    before.trans (spots_mono all sub)⟩, all, result⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
