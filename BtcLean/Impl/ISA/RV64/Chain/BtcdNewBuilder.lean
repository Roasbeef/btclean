import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BuilderTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes

/-!
  # btcd's NewScriptBuilder on RV64

  The function gets options. The only option here sets the size of the first array to five
  bytes. The caller has the option in its frame.

  Checked claims:
  * `leads_newBuilder`: the result is a new builder with an empty script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {c : Word}

set_option maxRecDepth 65536 in
/-- NewScriptBuilder gets one option. The option lies at `c`. -/
theorem leads_newBuilder (rt : Runtime G) (types : MerkleTypes S) (own : BuilderTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdBlockContextRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(r 10, 8), (c, 16)] (G.deep + 56)
      (3 * G.fee + 10))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (list : Shown G.p.readable 8 (r 10, 8)) (option : Shown G.p.readable 8 (c, 16))
    (count : r 11 = 1#64) (first : readLE m (r 10) 8 = c)
    (function : readLE m c 8 = 0x2fad08#64) (size : readLE m (c + 8#64) 8 = 5#64) :
    Leads G.p G.lib ⟨btcdRV64NewBuilderBase, r, m⟩ (Returned G ⟨btcdRV64NewBuilderBase, r, m⟩
      [(r 2 + 8#64, 24)] (3 * G.fee + 10) fun q heap => ∃ d,
        Fresh G m heap [] (q 10, 40) ∧ Fresh G m heap [] (d, 5) ∧ Apart (q 10, 40) (d, 5) ∧
        Owned G.p.readable G.p.writable 8 (q 10, 40) ∧ Owned G.p.readable G.p.writable 1 (d, 5) ∧
        BuilderAt heap (q 10) d 0 5) := by
  have flag := rt.flag
  go_start 56
  go_run
  go_call rt.newObject _ _ _ 8 8 with q heap ⟨fresh, mine, zeros⟩
  · exact own.config.own
  · exact own.config.read 0 8 8 (by decide)
  go_run
  go_run
  go_run
  go_call rt.makeSlice _ _ _ 1 0 5 1 with v heap ⟨fresh', array, _⟩
  · exact types.byte.own
  · exact types.byte.read 0 8 1 (by decide)
  go_run
  go_call rt.newObject _ _ _ 40 8 with u heap ⟨fresh2, cells, zeros'⟩
  · exact own.builder.own
  · exact own.builder.read 0 8 40 (by decide)
  go_run
  go_meet 0x2d4ab2 [5 ↦ v 10, 10] with w heap
  go_run
  go_return
  exact ⟨v 10, made _ (.head _), made _ (.tail _ (.head _)), by region, cells, array,
    by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory]⟩

end BtcLean.Impl.ISA.RV64.Chain
