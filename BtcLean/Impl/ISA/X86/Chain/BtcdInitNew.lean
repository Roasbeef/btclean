import BtcLean.Impl.ISA.RV64.Chain.HeaderGrown
import BtcLean.Impl.ISA.X86.Chain.BtcdInitNode

/-!
  # btcd's new block node on x86-64

  Checked claims:
  * `leads_initNew`: the new node is the last block of a chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (ChainAt Fresh Given)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {fs : Word} {f : Flags}
  {h : BlockHeader} {l : List BlockHeader}

/-- The new node is the last block of a chain. -/
theorem leads_initNew (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image m) (code : Linked G.p BtcdHeaderAMD64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 120)] [] (G.deep + 128 + 80 + 256)
      (10 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (obj : Owned (reads G.p) (writes G.p) 8 (r 0, 120))
    (head : HeaderAt G S (r 3) h) (parent : ChainAt G.base S (r 1) l) (low : l.length + 1 < 2 ^ 31)
    (some : r 0 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdAMD64InitNodeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64InitNodeBase, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 120)] (10 * G.fee)
        fun _ heap => ∃ w d cap, Fresh G.base m heap [] (w, 32) ∧
          Fresh G.base m heap [] (d, 8 * cap) ∧
          ChainAt G.base (S.keep heap [(r 0, 112), (w, 32), (d, 8 * cap)]) (r 0) (h :: l) ∧
          readLE heap (r 0) 8 = r 1 ∧ Symbolic.Bytes heap (r 0 + 16#64) h.hash.bytes) := by
  refine (leads_initNode rt big math hashes work code types globals ready spill obj head
    parent low).mono fun t back => { back with out := ?_ }
  have still : Still S.I S.start t.mem := fun x own =>
    (back.kept x ⟨ready.world.live x own, ready.world.plain x own,
      (ready.world.off x own).imp_right ready.stack.high.trans⟩
      (outside_iff.mpr fun s mem hit => (ready.able s mem x hit).2.2 own)).trans
      (ready.world.still x own)
  obtain ⟨w, d, cap, one, two, chain⟩ := back.out.chain still parent some obj.toShown low
  obtain ⟨_, _, _, _, _, words, _⟩ := id back.out
  exact ⟨w, d, cap, one, two, chain, words.parent, words.hash⟩

end BtcLean.Impl.ISA.X86.Chain
