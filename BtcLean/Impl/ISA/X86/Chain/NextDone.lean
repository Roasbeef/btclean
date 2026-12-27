import BtcLean.Impl.ISA.RV64.Chain.NextDone
import BtcLean.Impl.ISA.X86.Chain.NextOut
import BtcLean.Impl.ISA.X86.Chain.NextState
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The end of a successful run of btcd's script tokenizer on x86-64

  Checked claims:
  * `room_kept`: a run without allocations keeps the room of the heap.
  * `stored_word`: a small number comes back from four bytes.
  * The tactic `xnext_token` proves what the function returns for a token.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {start m : Memory}

/-- A run that has not taken anything from the heap. -/
theorem room_kept {a sp : Word} {depth c k : Nat} {ws w l n : List (Word × Nat)} {heap : Memory}
    (now : Now G.base S ⟨a, ws, c, start⟩ sp depth w l n k m) (all : c ≤ k)
    (stores : Changes w m heap) : G.heap.room start ≤ G.heap.room heap := by
  have : G.heap.room start + k ≤ G.heap.room heap + c := (now.stores stores).room
  omega

/-- A small number from a register of 32 bits that the program stores in four bytes. -/
theorem stored_word {x : BitVec 32} {n : Nat} (at_ : x = BitVec.ofNat 32 n) (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x >>> 0)) = BitVec.ofNat 64 n := by
  subst at_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- Prove that the function returns this token. The second term proves the new offset. The data
of the token are left to prove. -/
macro "xnext_token " read:term:max moved:term:max : tactic => `(tactic|
  refine .inr ⟨by xtx_fact, op, tail, _, _, here, $read, ⟨by simp only [readMemory],
    by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory]; exact stored_word $moved (by
      have := RV64.Chain.token_fits here $read; omega),
    by simp only [readMemory]⟩, by simp only [readMemory],
    room_kept now (by omega) (by region), ?_⟩)

end BtcLean.Impl.ISA.X86.Chain
