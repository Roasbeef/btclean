import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckPow
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall

/-!
  # btcd's header checks run in the simple program

  Checked claims:
  * `runs_checkPow`: checkProofOfWork returns for each header, each limit
    below 2^256 and all flags. So its theorem says something.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- A header at `a`. It is the start of a block without transactions. -/
def headerBytes (a : Nat) (h : BlockHeader) : List (BitVec 8) :=
  blockBytes a ⟨h, ⟨[], by decide⟩⟩

/-- Its size. -/
theorem headerBytes_length (a : Nat) (h : BlockHeader) : (headerBytes a h).length = 128 := by
  simp [headerBytes, blockBytes, sliceBytes, pointers, heads, bodies, h.prevBlockHash.length_val,
    h.merkleRoot.length_val]

/-- The bytes give a header. -/
theorem Holds.header {S : Given} {a : Nat} {h : BlockHeader} (at_ : Holds S a (headerBytes a h))
    (even : a % 8 = 0) : HeaderAt simple S (BitVec.ofNat 64 a) h := (Holds.block _ even at_).header

/-- checkProofOfWork returns in this program. -/
theorem runs_checkPow (h : BlockHeader) (limit : Nat) (small : limit < 2 ^ 256) (flags : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      HeaderAt G S (r 10) h ∧ r 12 = flags ∧
      Leads G.p G.lib ⟨btcdRV64CheckPowBase, r, m⟩
        (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
          Verdict G m heap q (powVerdict limit h (r 12 &&& 2#64 == 0#64))) := by
  have few : digits limit ≤ 4 := by
    have : Nat.size limit ≤ 256 := Nat.size_le.mpr small
    unfold digits
    omega
  obtain ⟨S, r, m, args, jumps, work, header, types, ready, spill, holds⟩ :=
    exists_call (headerBytes 0x0f001000 h ++ bigBytes 0x0f001080 limit)
      (by simp only [List.length_append, headerBytes_length, bigBytes, sliceBytes, le_length]
          omega)
      (fun k => if k = 10 then 0x0f001000#64 else if k = 11 then 0x0f001080#64 else flags)
      (spill := 24) (depth := 128 + 216) (calls := 8) (by decide) (by decide) (by decide)
  have one : r 10 = 0x0f001000#64 := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = 0x0f001080#64 := args 11 (by decide) (by decide) (by decide)
  have three : r 12 = flags := args 12 (by decide) (by decide) (by decide)
  have right := holds.right
  rw [headerBytes_length] at right
  have head : HeaderAt simple S (r 10) h := by
    rw [one]
    exact holds.left.header (by decide)
  have max := right.big (serve := fun pc => (table.lookup pc).getD id) (by decide) small
  rw [show BitVec.ofNat 64 (0x0f001000 + 128) = r 11 from two.symm] at max
  exact ⟨simple, S, r, m, head, three, leads_checkPow simple_runtime simple_bigLibrary
    simple_hashLibrary jumps work header types ready spill head max⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
