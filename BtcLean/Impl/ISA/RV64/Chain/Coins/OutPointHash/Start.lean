import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Saved
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Words

/-!
# The first word of an outpoint hash

Checked claims:

* `leads_hashStart`: the function loads the first word and mixes the key.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {o : OutPoint}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem leads_hashStart (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (table : HashStart p m) (site : HashSite p r o m) :
    Leads p lib ⟨coreRV64OutPointHashBase, r, m⟩ (Reached (coreRV64OutPointHashBase + 128#64)
      fun u heap => HashSaved p lib cell r m heap ∧ Mixing
        [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27]
        [15, 11, 14, 6] r (start (r 10) (r 11) |>.before (readLE m (r 12) 8))
        [(28, ((start (r 10) (r 11)).before (readLE m (r 12) 8)).v3 <<< 16),
          (16, readLE m (r 12) 8)] u) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  have code' := code .outPointHash
  rv_run code' 76
  refine leads_pause (known := fun heap => HashSaved p lib cell r m heap ∧
    readLE heap (r 2 - 64#64) 8 = readLE m (r 12) 8) ⟨⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, ?_⟩ ?_
  · apply read_ones <;> rv_fact <;> exact byte_again _ _
  rintro heap ⟨saved, read⟩
  refine name_regs fun w regs' => ?_
  have top : w 2 = r 2 - 96#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 10 := by subst regs'; rv_fact
  have w11 : w 11 = r 11 := by subst regs'; rv_fact
  have kept : Keeps [3, 4, 8, 9, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w r := by
    subst regs'; rv_keeps
  clear regs'
  have keep := changes_frozen (p := p) saved.changes (by simpa using by region)
  obtain ⟨startShown, startFixed, w0, w1, w2, w3⟩ := 
    HashStart.words (table.frozen keep)
  clear host code' code
  have code' := saved.code .outPointHash
  rv_run code' 128
  refine name_regs fun u regs => ?_
  subst regs
  refine reached ⟨saved, ?_⟩
  refine ⟨by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rv_fact
    simp [State.before, start, BitVec.xor_comm]
  · rv_fact
    simp [State.before, start]
  · rv_fact
    simp [State.before, start, BitVec.xor_comm]
  · rv_fact
    simp [State.before, start]
    ac_rfl
  · refine ⟨?_, by rv_fact, trivial⟩
    rv_fact
    simp [State.before, start]
    ac_rfl

end BtcLean.Impl.ISA.RV64.Chain
