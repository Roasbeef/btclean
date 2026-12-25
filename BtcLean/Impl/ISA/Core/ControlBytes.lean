import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Taproot.ScriptPath

/-!
  # The control block in memory

  Core never parses a control block into an object. It passes pointers into
  the bytes to its functions. This module relates the bytes at those pointers
  to the fields of the parsed control block.

  Checked claims:
  * One more level of the path gives one more branch hash.
  * The internal key, the leaf version, the parity and the path that Core
    reads are those of the parsed control block.
  * The check of the output key decides BIP341 script-path verification.
-/

namespace BtcLean.Impl.ISA.Core.ControlBytes

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot
open ShaReply (argument)

variable {m : Memory} {a : Word} {k n : Nat}

/-- The hash of level `j` in the control block at `a`. -/
def level (m : Memory) (a : Word) (j : Nat) : List UInt8 :=
  argument m (a + word (33 + 32 * j)) 32#64

/-- The hashes of the path, from the leaf to the root. -/
def path (m : Memory) (a : Word) (k : Nat) : List (List UInt8) := (List.range k).map (level m a)

/-- The root for one more level. -/
theorem path_succ (m : Memory) (leaf : List UInt8) (a : Word) (j : Nat) :
    merkleRootOfPath leaf (path m a (j + 1)) =
      tapBranchHash (merkleRootOfPath leaf (path m a j)) (level m a j) := by
  simp [merkleRootOfPath, path, List.range_succ]

private theorem size (fit : n < 2 ^ 64) : (argument m a (word n)).length = n := by
  rw [argument, List.length_ofFn, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

/-- Part of a range that was read. -/
private theorem part (i l : Nat) (inside : i + l ≤ n) (fit : n < 2 ^ 64) :
    ((argument m a (word n)).drop i).take l = argument m (a + word i) (word l) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, size fit, size (by omega)]
    omega
  · intro j _ _
    simp only [List.getElem_take, List.getElem_drop, argument, List.getElem_ofFn]
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]

/-- The bytes at `a` parse to the fields that Core reads. -/
theorem parse (small : k ≤ 128) :
    ControlBlock.parse (argument m a (word (33 + 32 * k))) = some
      { leafVersion := UInt8.ofBitVec (m a) &&& 0xfe
        outputKeyOddY := UInt8.ofBitVec (m a) &&& 1 == 1
        internalKey := argument m (a + 1) 32#64
        path := path m a k } := by
  have fit : 33 + 32 * k < 2 ^ 64 := by omega
  have valid : ControlBlock.ValidLength (argument m a (word (33 + 32 * k))).length :=
    (ControlBlock.validLength_iff _).mpr ⟨k, small, size fit⟩
  have full := size (m := m) (a := a) fit
  have key := part (m := m) (a := a) 1 32 (n := 33 + 32 * k) (by omega) fit
  have levels (j : Nat) (lt : j < k) :=
    part (m := m) (a := a) (33 + 32 * j) 32 (n := 33 + 32 * k) (by omega) fit
  have head : (argument m a (word (33 + 32 * k)))[0]? = some (UInt8.ofBitVec (m a)) := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [argument, word]
  unfold ControlBlock.parse
  rw [ite_eq_left valid]
  generalize argument m a (word (33 + 32 * k)) = bytes at valid full key levels head
  match bytes, full with
  | first :: rest, full =>
    obtain rfl : first = UInt8.ofBitVec (m a) := Option.some.inj head
    have count : ((UInt8.ofBitVec (m a) :: rest).length - 33) / 32 = k := by omega
    simp only [count]
    congr 2
    refine List.map_congr_left fun j mem => ?_
    rw [level, List.drop_drop]
    have := levels j (List.mem_range.mp mem)
    rw [show 33 + 32 * j = (32 + 32 * j) + 1 by omega, List.drop_succ_cons] at this
    rw [show 33 + 32 * j = (32 + 32 * j) + 1 by omega]
    exact this

/-- The verdict on the output key, for the leaf hash of the script and the
path in the control block, is the one of BIP341. -/
theorem verdict {out script : List UInt8} (small : k ≤ 128) (len : out.length = 32) :
    decide (tweakPubKey (argument m (a + 1) 32#64)
      (merkleRootOfPath (tapLeafHash (UInt8.ofBitVec (m a) &&& 0xfe) script) (path m a k)) =
        some (UInt8.ofBitVec (m a) &&& 1 == 1, out)) =
      verifyScriptPath out (argument m a (word (33 + 32 * k))) script := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, verifyScriptPath_eq_true_iff, parse small]
  simp [len, ControlBlock.merkleRoot]

end BtcLean.Impl.ISA.Core.ControlBytes
