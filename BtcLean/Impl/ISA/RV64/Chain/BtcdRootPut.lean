import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep

/-!
  # Adding an id to the merkle store in btcd's merkle root on RV64

  The method calcMerkleRoot copies the id of a transaction twice and passes it to the
  method `add`. The code has four copies of this part.

  Checked claims:
  * `leads_rootPut1` to `leads_rootPut4`: the store has one more leaf behind each of these parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The part from `pc` on adds the hash behind X10 and ends at `back`. -/
def RootPut (pc back : Word) : Prop :=
  ∀ {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat} {roots : List Hash256}
    {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {y : Hash256} {post : State → Prop},
    RootRoom G S c → RootState G S c d cap count roots more (e + 2 * G.fee) m → r 2 = c.sp →
    r 27 = G.thread → Shown G.p.readable 1 (r 10, 32) →
    Away (r 10, 32) [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] →
    Symbolic.Bytes m (r 10) y.bytes → Filled count roots → count < 2 ^ 63 →
    (∀ d' cap' q heap, q 2 = c.sp → q 27 = G.thread →
      RootState G S c d' cap' (count + 1) (carry count roots y) more e heap →
      readLE heap (c.sp + 80#64) 8 = readLE m (c.sp + 80#64) 8 →
      Leads G.p G.lib ⟨back, q, heap⟩ post) →
    Leads G.p G.lib ⟨pc, r, m⟩ post

set_option hygiene false in
/-- Prove one of the four parts. -/
macro (name := rootPutTactic) "root_put" : tactic => `(tactic| (
  intro G S c d cap count e roots more m r y post fix st top thread shown away value filled big next
  have frame := fix.frame
  have args := fix.args
  have self := st.self
  have code := st.code
  have jumps := st.jumps
  have sizes := st.sizes
  have small := st.small
  go_run 170 408 626 814
  go_copy one
  replace value := value.copy y.length_val.le copy
  have index : readLE one (c.sp + 80#64) 8 = readLE m (c.sp + 80#64) 8 := by simp only [readMemory]
  replace self : readLE one (c.sp + 128#64) 8 = c.s := by simp only [readMemory]
  replace changes := changes.parts (qs := [(c.sp + 8#64, 80)]) fun u mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
  replace st := st.locals fix jumps code sizes changes
  clear copy changes
  go_run 252 490 708 896
  go_copy two
  replace value := value.copy y.length_val.le copy
  have index' : readLE two (c.sp + 80#64) 8 = readLE one (c.sp + 80#64) 8 := by
    simp only [readMemory]
  replace self : readLE two (c.sp + 128#64) 8 = c.s := by simp only [readMemory]
  replace changes := changes.parts (qs := [(c.sp + 8#64, 80)]) fun u mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
  replace st := st.locals fix jumps code sizes changes
  clear copy changes
  go_run
  refine leads_rootAdd fix st (by tx_fact) (by tx_fact) (by simp only [↓readPut]; decide)
    (by tx_fact) value filled big fun d' cap' q heap top thread st same => ?_
  exact next d' cap' q heap top thread st ((same.trans index').trans index)))

set_option maxRecDepth 65536 in
/-- The part where the loop asks for ids with witnesses. -/
theorem leads_rootPut1 : RootPut 0x2eaaba#64 0x2eab62#64 := by
  root_put

set_option maxRecDepth 65536 in
/-- The part where the loop asks for ids. -/
theorem leads_rootPut2 : RootPut 0x2eaba8#64 0x2eac50#64 := by
  root_put

set_option maxRecDepth 65536 in
/-- The part where the last id with witnesses counts twice. -/
theorem leads_rootPut3 : RootPut 0x2eac82#64 0x2ead2a#64 := by
  root_put

set_option maxRecDepth 65536 in
/-- The part where the last id counts twice. -/
theorem leads_rootPut4 : RootPut 0x2ead3e#64 0x2eade6#64 := by
  root_put

end BtcLean.Impl.ISA.RV64.Chain
