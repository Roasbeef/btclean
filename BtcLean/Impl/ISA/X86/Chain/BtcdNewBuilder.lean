import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.X86.Chain.BtcdMerkleAdd
import BtcLean.Impl.ISA.X86.Chain.HeightLibs

/-!
  # btcd's NewScriptBuilder on x86-64

  The function gets options. The only option here sets the size of the first array to five
  bytes. The caller has the option in its frame.

  Checked claims:
  * `leads_newBuilder`: the result is a new builder with an empty script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh BuilderAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {c : Word} {f : Flags}
  {fs : Word}

set_option maxRecDepth 65536 in
/-- NewScriptBuilder gets one option. The option lies at `c`. -/
theorem leads_newBuilder (rt : Runtime G) (types : MerkleTypes S) (own : BuilderTypes S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [(r 0, 8), (c, 16)] (G.deep + 64)
      (3 * G.fee + 10))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (list : Shown (reads G.p) 8 (r 0, 8)) (option : Shown (reads G.p) 8 (c, 16))
    (count : r 3 = 1#64) (first : readLE m (r 0) 8 = c)
    (function : readLE m c 8 = 0x7cacc0#64) (size : readLE m (c + 8#64) 8 = 5#64) :
    Leads G.p G.lib ⟨btcdAMD64NewBuilderBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64NewBuilderBase, r, f, m, fs⟩
        [(r 4 + 8#64, 24)] (3 * G.fee + 10) fun q heap => ∃ d,
          Fresh G.base m heap [] (q 0, 40) ∧ Fresh G.base m heap [] (d, 5) ∧
          Apart (q 0, 40) (d, 5) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 40) ∧
          Owned (reads G.p) (writes G.p) 1 (d, 5) ∧ BuilderAt heap (q 0) d 0 5) := by
  have own1 : Within S.I (0xa18380#64, 48) := own.config.own
  have wide1 : readLE S.start 0xa18380#64 8 = 8#64 := own.config.read 0 8 8 (by decide)
  have own2 : Within S.I (0xa3f0a0#64, 48) := own.builder.own
  have wide2 : readLE S.start 0xa3f0a0#64 8 = 40#64 := own.builder.read 0 8 40 (by decide)
  have own3 : Within S.I (0x9d54c0#64, 48) := types.byte.own
  have wide3 : readLE S.start 0x9d54c0#64 8 = 1#64 := types.byte.read 0 8 1 (by decide)
  have flag := rt.flag
  xgo_start 56
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 8 8 with q heap ⟨fresh, mine, zeros⟩
  xgo_run
  xgo_run
  xgo_run
  xgo_call rt.makeSlice _ _ _ _ _ 1 0 5 1 with v heap ⟨fresh', array, _⟩
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 40 8 with u heap ⟨fresh2, cells, zeros'⟩
  xgo_run
  xgo_meet 0x79ad7a [0, 1 ↦ v 0] with w heap
  xgo_run
  xgo_return
  exact ⟨v 0, made _ (.head _), made _ (.tail _ (.head _)), by region, cells, array,
    by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory]⟩

end BtcLean.Impl.ISA.X86.Chain
