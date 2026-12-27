import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep

/-!
  # The return of btcd's merkle root on RV64

  The method calcMerkleRoot ends when the store has one root. The code has two copies
  of this part.

  Checked claims:
  * `leads_rootDone1`, `leads_rootDone2`: the method returns this root.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The part from `pc` on returns the only root. The method was entered at `start` with
the registers `u`. -/
def RootDone (pc : Word) : Prop :=
  ∀ {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e cost : Nat} {h : Hash256}
    {more writes : List (Word × Nat)} {m start : Memory} {r u : Nat → Word} {entry : Word},
    RootRoom G S c → RootState G S c d cap count [h] more e m → r 2 = c.sp → r 27 = G.thread →
    r 10 = c.s → c.A = ⟨u 2, writes, cost, start⟩ → c.sp + 88#64 = u 2 → c.back = u 1 →
    (u 1).toNat % 2 = 0 → u 27 = G.thread →
    Leads G.p G.lib ⟨pc, r, m⟩ (Returned G ⟨entry, u, start⟩ writes cost fun _ heap => ∃ new,
      NewCaches G start c.hs c.bs c.txs new heap ∧ Symbolic.Bytes heap (u 2 + 8#64) h.bytes)

set_option hygiene false in
/-- Prove one of the two parts. -/
macro (name := rootDoneTactic) "root_done" : tactic => `(tactic| (
  intro G S c d cap count e cost h more writes m start r u entry fix st top thread store call base
    back link thread'
  have frame := fix.frame
  have args := fix.args
  have own := fix.store
  obtain ⟨jumps, code, sizes, now, boxes, array, away, small, ⟨data, len', room, leaves, value, -⟩,
    fit, link', self', list', len, flag⟩ := st
  simp only [List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero] at len' value fit
  have part : Part (d, 32) (d, 32 * cap) := .head (by omega)
  have place : Owned G.p.readable G.p.writable 8 (d, 32) := by
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      slot_owned array (i := 0) fit
  have clear : Away (d, 32) [(c.sp, 88), (c.s, 32), (c.sp + 96#64, 72)] := fun s mem =>
    apart_parts (away s mem) part .refl
  go_run 1002 1354
  go_copy heap
  replace value := value.copy h.length_val.le copy
  have changes' : Changes [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] m heap := by
    region
  replace boxes := boxes.stores now.able (by region) changes'
  go_run
  rw [call] at now boxes
  refine now.back changes' link back (by simpa only [↓readPut] using base)
    (by simp only [↓readPut]; exact thread'.symm) fun _ => ⟨more, ⟨boxes.fresh, boxes.caches⟩, ?_⟩
  rwa [← base, BitVec.add_assoc]))

set_option maxRecDepth 65536 in
/-- The end behind the loop over one transaction. -/
theorem leads_rootDone1 : RootDone 0x2eadec#64 := by
  root_done

set_option maxRecDepth 65536 in
/-- The end behind the loop that joins the last roots. -/
theorem leads_rootDone2 : RootDone 0x2eaf0c#64 := by
  root_done

end BtcLean.Impl.ISA.RV64.Chain
