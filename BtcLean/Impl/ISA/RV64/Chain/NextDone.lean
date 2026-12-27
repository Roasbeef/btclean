import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.NextOut
import BtcLean.Impl.ISA.RV64.Chain.NextState
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The end of a successful run of btcd's script tokenizer

  Checked claims:
  * `room_kept`: a run without allocations keeps the room of the heap.
  * `token_fits`: the token lies in the script.
  * The tactic `next_token` proves what the function returns for a token.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {u : Nat → Word} {start m : Memory} {off : Nat}
  {script tail : List UInt8} {op : UInt8}

/-- A run that has not taken anything from the heap. -/
theorem room_kept {sp : Word} {depth c k : Nat} {ws w l n : List (Word × Nat)} {heap : Memory}
    (now : Now G S ⟨u 2, ws, c, start⟩ sp depth w l n k m) (all : c ≤ k)
    (stores : Changes w m heap) : G.heap.room start ≤ G.heap.room heap := by
  have := (now.stores stores).room
  dsimp only at this
  omega

/-- A small number that the program stores in four bytes. -/
theorem stored_four {x : Word} {n : Nat} (at_ : x = BitVec.ofNat 64 n) (small : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x >>> 0)) = BitVec.ofNat 64 n := by
  subst at_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The token behind which the tokenizer stands lies in the script. -/
theorem token_fits {tok : Script.Token} {rest : List UInt8} (here : script.drop off = op :: tail)
    (read : Script.Token.read op tail = some (tok, rest)) :
    off + tok.byteSize + rest.length = script.length := by
  have := (Script.Token.read_consumes read).2.2.2
  rw [← here, List.length_drop] at this
  have pos : (script.drop off).length ≠ 0 := by rw [here]; simp
  rw [List.length_drop] at pos
  omega

set_option hygiene false in
/-- Prove that the function returns this token. The second term proves the new offset. The data of
the token remains. -/
macro "next_token " read:term:max moved:term:max : tactic => `(tactic|
  refine .inr ⟨by tx_fact, op, tail, _, _, here, $read, ⟨by simp only [readMemory],
    by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory]; exact stored_four $moved (by have := token_fits here $read; omega),
    by simp only [readMemory]⟩, by simp only [readMemory],
    room_kept now (by omega) (by region), ?_⟩)

end BtcLean.Impl.ISA.RV64.Chain
