import BtcLean.Impl.ISA.X86.Chain.BtcdRootStep

/-!
  # Adding an id to the merkle store in btcd's merkle root on x86-64

  The method calcMerkleRoot copies the id of a transaction twice and passes it to the
  method `add`. The code has four copies of this part.

  Checked claims:
  * `leads_rootPut1` to `leads_rootPut4`: the store has one more leaf behind each of these parts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The part from `pc` on adds the hash behind RAX and ends at `back`. -/
def RootPut (pc back : Word) : Prop :=
  ∀ {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat} {roots : List Hash256}
    {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {y : Hash256} {f : Flags} {fs : Word}
    {post : State → Prop},
    RootRoom G S c → RootState G S c d cap count roots more (e + 2 * G.fee) m →
    Midway G 88 c.u c.start r m → Shown (reads G.p) 1 (r 0, 32) →
    Away (r 0, 32) (rootRanges (c.u 4) c.s d cap) →
    Symbolic.Bytes m (r 0) y.bytes → Filled count roots → count < 2 ^ 63 →
    (∀ d' cap' q g heap, Midway G 88 c.u c.start q heap →
      RootState G S c d' cap' (count + 1) (carry count roots y) more e heap →
      readLE heap (c.u 4 + 18446744073709551600#64) 8 =
        readLE m (c.u 4 + 18446744073709551600#64) 8 →
      Leads G.p G.lib ⟨back, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post

set_option hygiene false in
/-- Prove one of the four parts. -/
macro (name := rootPutTactic) "xroot_put " back:num : tactic => `(tactic| (
  intro G S c d cap count e roots more m r y f fs post fix st mid shown far value filled big next
  have old := st
  root_open fix st mid
  xgo_run
  refine leads_rootAdd (back := BitVec.ofNat 64 $back) fix (old.locals fix code sizes (by region))
    (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xgo_side) (by xgo_hash value with y.length_val)
    filled big fun d' cap' q g heap mid st same => ?_
  exact next d' cap' q g heap mid st (same.trans (by xtx_fact))))

set_option maxRecDepth 65536 in
/-- The part where the loop asks for ids with witnesses. -/
theorem leads_rootPut1 : RootPut 0x7b6c58#64 0x7b6c91#64 := by
  xroot_put 0x7b6c91

set_option maxRecDepth 65536 in
/-- The part where the loop asks for ids. -/
theorem leads_rootPut2 : RootPut 0x7b6cb5#64 0x7b6cee#64 := by
  xroot_put 0x7b6cee

set_option maxRecDepth 65536 in
/-- The part where the last id with witnesses counts twice. -/
theorem leads_rootPut3 : RootPut 0x7b6d25#64 0x7b6d5e#64 := by
  xroot_put 0x7b6d5e

set_option maxRecDepth 65536 in
/-- The part where the last id counts twice. -/
theorem leads_rootPut4 : RootPut 0x7b6d6c#64 0x7b6da5#64 := by
  xroot_put 0x7b6da5

end BtcLean.Impl.ISA.X86.Chain
