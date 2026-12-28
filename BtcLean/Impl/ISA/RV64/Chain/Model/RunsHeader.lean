import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderSanity
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall

/-!
  # btcd's header checks run in the simple program

  Checked claims:
  * `runs_checkPow`: checkProofOfWork returns for each header, each limit
    below 2^256 and all flags. So its theorem says something.
  * `runs_headerSanity`: the same for CheckBlockHeaderSanity and each time that
    the clock can show.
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

/-- A header and a limit in memory. -/
def powBytes (h : BlockHeader) (limit : Nat) : List (BitVec 8) :=
  headerBytes 0x0f001000 h ++ bigBytes 0x0f001080 limit

/-- They are small. -/
theorem powBytes_length (h : BlockHeader) {limit : Nat} (small : limit < 2 ^ 256) :
    (powBytes h limit).length ≤ 0x100000 := by
  have few : digits limit ≤ 4 := by
    have : Nat.size limit ≤ 256 := Nat.size_le.mpr small
    unfold digits
    omega
  simp only [powBytes, List.length_append, headerBytes_length, bigBytes, sliceBytes, le_length]
  omega

/-- The bytes give a header and a limit. -/
theorem Holds.pow {S : Given} {h : BlockHeader} {limit : Nat}
    (at_ : Holds S 0x0f001000 (powBytes h limit)) (small : limit < 2 ^ 256) :
    HeaderAt simple S 0x0f001000#64 h ∧
      BigAt simple S 0x0f001080#64 0x0f0010a0#64 (digits limit) (digits limit) limit := by
  have right := at_.right
  rw [headerBytes_length] at right
  exact ⟨at_.left.header (by decide), right.big (by decide) small.le⟩

/-- checkProofOfWork returns in this program. -/
theorem runs_checkPow (h : BlockHeader) (limit : Nat) (small : limit < 2 ^ 256) (flags : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      HeaderAt G S (r 10) h ∧ r 12 = flags ∧
      Leads G.p G.lib ⟨btcdRV64CheckPowBase, r, m⟩
        (Returned G ⟨btcdRV64CheckPowBase, r, m⟩ [(r 2 + 8#64, 24)] (8 * G.fee) fun q heap =>
          RuleVerdict G m heap q (powVerdict limit h (r 12 &&& 2#64 == 0#64))) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (powBytes h limit) (powBytes_length h small)
    (fun k => if k = 10 then 0x0f001000#64 else if k = 11 then 0x0f001080#64 else flags)
    (spill := 24) (depth := 128 + 216) (calls := 8) (by decide) (by decide) (by decide)
  have one : r 10 = 0x0f001000#64 := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = 0x0f001080#64 := args 11 (by decide) (by decide) (by decide)
  have three : r 12 = flags := args 12 (by decide) (by decide) (by decide)
  obtain ⟨head, max⟩ := call.holds.pow small
  rw [← one] at head
  rw [← two] at max
  exact ⟨simple, S, r, m, head, three, leads_checkPow simple_runtime simple_bigLibrary
    simple_hashLibrary call.jumps call.work call.header call.types call.ready call.spill head max⟩

/-- CheckBlockHeaderSanity returns in this program. The clock shows `now`. -/
theorem runs_headerSanity (h : BlockHeader) (limit : Nat) (small : limit < 2 ^ 256) (flags : Word)
    (now : Nat) (soon : now < 2 ^ 40) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      HeaderAt G S (r 10) h ∧ r 14 = flags ∧
      Leads G.p G.lib ⟨btcdRV64HeaderSanityBase, r, m⟩
        (Returned G ⟨btcdRV64HeaderSanityBase, r, m⟩ [(r 2 + 8#64, 40)] (12 * G.fee) fun q heap =>
          ∃ e, SanityVerdict limit h (r 14 &&& 2#64 == 0#64) (· = now) e ∧
            RuleVerdict G m heap q e) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (powBytes h limit) (powBytes_length h small)
    (fun k => if k = 10 then 0x0f001000#64 else if k = 11 then 0x0f001080#64 else
      if k = 12 then 0x5ebc50#64 else if k = 13 then BitVec.ofNat 64 now else flags)
    (spill := 40) (depth := 344 + 96) (calls := 12) (by decide) (by decide) (by decide)
  have one : r 10 = 0x0f001000#64 := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = 0x0f001080#64 := args 11 (by decide) (by decide) (by decide)
  have three : r 12 = 0x5ebc50#64 := args 12 (by decide) (by decide) (by decide)
  have four : r 13 = BitVec.ofNat 64 now := args 13 (by decide) (by decide) (by decide)
  have five : r 14 = flags := args 14 (by decide) (by decide) (by decide)
  obtain ⟨head, max⟩ := call.holds.pow small
  rw [← one] at head
  rw [← two] at max
  have clock := simple_clock (BitVec.ofNat 64 now)
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt soon] at clock
  exact ⟨simple, S, r, m, head, five, leads_headerSanity simple_runtime simple_bigLibrary
    simple_hashLibrary clock call.jumps call.work call.header call.time call.types call.tables
    call.globals call.ready call.spill head max three four⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
