import BtcLean.Impl.ISA.X86.Chain.BtcdRootStep

/-!
  # The return of btcd's merkle root on x86-64

  The method calcMerkleRoot ends when the store has one root. The code has two copies
  of this part.

  Checked claims:
  * `leads_rootDone1`, `leads_rootDone2`: the method returns this root.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NewCaches Boxes)
open BtcLean.Impl.ISA.RV64.Chain (slot_owned)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The part from `pc` on returns the only root. -/
def RootDone (pc : Word) : Prop :=
  ∀ {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat} {h : Hash256}
    {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {entry fs : Word} {f g : Flags},
    RootRoom G S c → RootState G S c d cap count [h] more e m → Midway G 88 c.u c.start r m →
    r 0 = c.s → r 2 = c.u 4 + 8#64 →
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩
      (Returned G ⟨entry, c.u, g, c.start, fs⟩ c.writes c.cost fun _ heap =>
        ∃ new, NewCaches G.base c.start c.hs c.bs c.txs new heap ∧
          Symbolic.Bytes heap (c.u 4 + 8#64) h.bytes)

set_option hygiene false in
/-- Prove one of the two parts. -/
macro (name := rootDoneTactic) "xroot_done" : tactic => `(tactic| (
  intro G S c d cap count e h more m r entry fs f g fix st mid store' result
  have link := fix.link
  have ⟨low_zero, high_zero⟩ := fix.zero
  root_open fix st mid
  clear fix
  obtain ⟨u, start, writes_, cost, s, a, witness, bs, txs, hs⟩ := c
  dsimp only [RootCall.A] at *
  obtain ⟨data, size, room, leaves, value, -⟩ := at_
  simp only [List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    at size value fit
  have part : Part (d, 32) (d, 32 * cap) := .head (by omega)
  have place : Owned (reads G.p) (writes G.p) 8 (d, 32) := by
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      slot_owned array (i := 0) fit
  have clear : Away (d, 32) [(u 4 + 18446744073709551520#64, 96), (s, 32),
      (u 4 + 8#64, 72), (u 4, 8)] := fun s mem => apart_parts (away s mem) part .refl
  xgo_run
  refine leads_have (fun heap => Boxes G.base S ⟨u 4, writes_, cost, start⟩
    (u 4 + 18446744073709551520#64) (rootRanges (u 4) s d cap) bs txs hs more heap)
    (boxes.stores now.able (by region) (by region)) fun boxes => ?_
  xgo_return
  exact ⟨more, ⟨boxes.fresh, boxes.caches⟩, by xgo_hash value with h.length_val⟩))

set_option maxRecDepth 65536 in
/-- The end behind the loop over one transaction. -/
theorem leads_rootDone1 : RootDone 0x7bbbd4#64 := by
  xroot_done

set_option maxRecDepth 65536 in
/-- The end behind the loop that joins the last roots. -/
theorem leads_rootDone2 : RootDone 0x7bbc43#64 := by
  xroot_done

end BtcLean.Impl.ISA.X86.Chain
