import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Turning

/-!
# The start of the hash function for an outpoint on x86-64

Checked claims:

* `outPointStart`: the function sets up the state and does the first round.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_swap xor_swap)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {o : OutPoint}

/-- The state for a key, with the constants of the machine code. -/
private theorem start_words (a b : Word) : SipHash.start a b =
    ⟨a ^^^ 8317987319222330741#64, b ^^^ 7237128888997146477#64, a ^^^ 7816392313619706465#64,
      b ^^^ 8387220255154660723#64⟩ := rfl

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem outPointStart (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (site : HashSite p r o m) :
    Leads p lib ⟨coreAMD64OutPointHashBase, r, f, m, fs⟩ (Turning p fs r m 140#64 [9, 2, 6, 0]
      ((SipHash.start (r 7) (r 6)).before (readLE m (r 2) 8)).round
        [(7, r 2), (8, readLE m (r 2) 8), (1, r 1)]) := by
  obtain ⟨link, df, stack, top, shown, bytes, vout, apart⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .outPointHash
  x_run code' 140
  refine reached ⟨by x_fact, by x_fact, by x_fact, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, trivial⟩,
    by x_fact, by region, by x_fact⟩
  all_goals
    x_mix
    try simp only [start_words, BitVec.add_assoc, BitVec.xor_assoc, BitVec.add_comm, add_swap,
      BitVec.xor_comm, xor_swap]

end BtcLean.Impl.ISA.X86.Chain
